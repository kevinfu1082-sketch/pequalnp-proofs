"""Trim a text RUP-only LRAT proof and serialize it for the project's Lean kernel checker."""
import collections
from pathlib import Path

here = Path(__file__).parent
stem = here / "PromiseCore346"
db = {}
for line in stem.with_suffix(".cnf").read_text().splitlines():
    if line.startswith(("p", "c")) or not line.strip():
        continue
    xs = list(map(int, line.split()))
    assert xs[-1] == 0
    db[len(db) + 1] = frozenset(xs[:-1])
original = len(db)
hints = {}
for line in stem.with_suffix(".lrat").open():
    ws = line.split()
    if len(ws) < 2 or ws[1] == "d":
        continue
    nums = list(map(int, ws))
    sep = nums.index(0, 1)
    key = nums[0]
    assert nums[-1] == 0 and key not in db
    db[key] = frozenset(nums[1:sep])
    hints[key] = nums[sep + 1:-1]
    if not db[key]:
        last = key
        break

used, stack = set(), [last]
while stack:
    key = stack.pop()
    if key in used:
        continue
    used.add(key)
    stack.extend(hints.get(key, []))
freq = collections.Counter(h for k in used if k in hints for h in hints[k])
names = {k: i for i, k in enumerate(sorted(used, key=lambda k: (-freq[k], k)))}
keys = [names[i]+1 if i in used else 0 for i in range(1, original+1)]

def lit(x):
    return 2*abs(x) + int(x < 0)

tokens = []
steps = []
for k in sorted(used):
    if k <= original:
        continue
    clause = db[k]
    false = set(clause)
    start = len(tokens)
    tokens.extend([names[k], *(lit(x) for x in sorted(clause)), 0])
    for h in hints[k]:
        assert h > 0 and h < k
        avail = db[h] - false
        tokens.append(names[h])
        if not avail:
            break
        assert len(avail) == 1, (k, h)
        unit = next(iter(avail))
        tokens.append(lit(unit))
        false.add(-unit)
    else:
        raise ValueError(f"no conflict at {k}")
    steps.append((k,start,len(tokens)))

width = max(max(tokens), max(keys)).bit_length()
def packed(values):
    n = max(1, 1400//width)
    for at in range(0, len(values), n):
        v = 1
        for x in reversed(values[at:at+n]):
            v = (v << width) | x
        yield v

def emit(out, name, seq):
    words = list(packed(seq))
    subs = []
    for i in range(0, len(words), 64):
        sub = f"{name}_{i//64}"
        subs.append(sub)
        out.write(f"def {sub} : List Nat := [\n")
        out.write(",\n".join(map(str, words[i:i+64])))
        out.write("]\n\n")
    out.write(f"def {name} : List Nat := " + " ++ ".join(subs) + "\n\n")

outpath = here / "PromiseCoreCert.lean"
with outpath.open("w", encoding="utf-8", newline="\n") as out:
    out.write("import PEqualNP.Library.LRAT.PromiseGen\n\n")
    out.write("namespace PEqualNP.Local.CoreCert\nopen PEqualNP.Library.LRAT\n")
    out.write("def formula := Link.enc2 6 6 (Promise.gMask 3 3 346) (Promise.repRows 3 3)\n")
    out.write("set_option maxRecDepth 1000000\n")
    emit(out, "keys", keys)
    out.write("set_option maxHeartbeats 0\n")
    chunks = [[]]
    for k,a,b in steps:
        if chunks[-1] and b-chunks[-1][0][1] > 23000:
            chunks.append([])
        chunks[-1].append((k,a,b))
    future = [set() for _ in chunks]
    for idx in range(len(chunks)-1,0,-1):
        live = future[idx-1]
        live.update(future[idx])
        for k,_,_ in reversed(chunks[idx]):
            live.discard(k)
            live.update(hints[k])
    for i, chunk in enumerate(chunks):
        emit(out, f"proof{i}", tokens[chunk[0][1]:chunk[-1][2]])
        if i < len(chunks)-1:
            data = []
            for k in sorted(future[i]):
                data.extend([names[k]+1, *(lit(v) for v in sorted(db[k])), 0])
            emit(out, f"boundary{i}", data)
            out.write(f"noncomputable def b{i} := decodeF (unpack {width} boundary{i})\n")
        if i == 0:
            fn = f"checkFirst_sound formula (unpack {width} keys) {width} proof{i} b{i}"
            typ = f"∀ a, (∀ c ∈ formula, ClauseSat a c) → EntriesSat a b{i}"
        elif i < len(chunks)-1:
            fn = f"checkSeg_sound b{i-1} {width} proof{i} b{i}"
            typ = f"∀ a, EntriesSat a b{i-1} → EntriesSat a b{i}"
        else:
            fn = f"checkLast_sound b{i-1} {width} proof{i}"
            typ = f"∀ a, EntriesSat a b{i-1} → False"
        out.write(f"theorem stage{i} : {typ} := {fn} (by decide +kernel)\n\n")
    out.write("theorem lower : ¬ PEqualNP.Represents.RepSizeAtMost "
              "(fun (i j : Fin 3) => Nat.testBit 346 (3*i.val+j.val)) 6 := by\n"
              "  apply Promise.rep_lower_mask 3 3 346 6\n  rintro ⟨a, ha⟩\n")
    term = "ha"
    for i in range(len(chunks)):
        term = f"(stage{i} a {term})"
    out.write(f"  exact {term}\n\nend PEqualNP.Local.CoreCert\n")
print(f"Independently replayed {len(used & hints.keys())} derived clauses; "
      f"{len(tokens)} tokens; width {width}; "
      f"{(here/'PromiseCoreCert.lean').stat().st_size} Lean source bytes.")
