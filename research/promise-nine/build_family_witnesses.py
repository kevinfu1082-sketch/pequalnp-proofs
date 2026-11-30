"""Emit explicit column-grouped circuits; validate before asking Lean to replay them."""
from collections import defaultdict
from pathlib import Path

tables = [20495459, 20495789, 20497891, 20497901, 24618215, 24618281, 24620391, 24620395, 24689961]

def build(mask):
    gates = []
    def add(op, a, b):
        gates.append((op, a, b))
        return len(gates) + 9
    def disj(xs):
        a, *tail = xs
        for b in tail:
            a = add("or", a, b)
        return a
    groups = defaultdict(list)
    for col in range(5):
        key = tuple(i for i in range(5) if mask & (1 << (5*i+col)))
        if key:
            groups[key].append(5+col)
    terms = []
    for rows, cols in groups.items():
        if len(rows) == 5:
            terms.append(disj(cols))
        elif len(cols) == 5:
            terms.append(disj(rows))
        else:
            terms.append(add("and", disj(rows), disj(cols)))
    out = disj(terms)
    assert len(gates) == 11
    for i in range(5):
        for j in range(5):
            wires = [k in (i, 5+j) for k in range(10)]
            for op,a,b in gates:
                wires.append(wires[a] and wires[b] if op == "and" else wires[a] or wires[b])
            assert wires[out] == bool((mask >> (5*i+j)) & 1)
    return gates, out

with Path(__file__).with_name("PromiseNine.lean").open("w", encoding="utf-8", newline="\n") as f:
    f.write("""import PromiseCoreFamily
import PromiseCoreCert

namespace PEqualNP.Local.Nine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Local.CoreFamily

def budget (t s : Nat) := ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 10 C ∧
  C.size ≤ s ∧ Represents (rect t) C

theorem noTen {x : Nat × Sel × Sel} (hx : x ∈ cases) : ¬ budget x.1 10 := by
  rintro ⟨C, hm, _, hs, hr⟩
  exact PEqualNP.Local.CoreCert.lower (reduce (matches_all x hx) ⟨C, hm, hs, hr⟩)

""")
    for mask in tables:
        gates,out = build(mask)
        gs = ", ".join(f"⟨.{op}, [{a},{b}]⟩" for op,a,b in gates)
        f.write(f"def w{mask} : Circuit := ⟨[{gs}], {out}⟩\n\n")
        f.write(f"""set_option maxRecDepth 8192 in
theorem upper{mask} : budget {mask} 11 := by
  refine ⟨w{mask}, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w{mask}]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

""")
    f.write("""theorem familyExact (x : Nat × Sel × Sel) (hx : x ∈ cases) :
    IsLeast {s : Nat | budget x.1 s} 11 := by
  have low := noTen hx
  constructor
  · simp only [cases, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with """ + " | ".join("rfl" for _ in tables) + "\n")
    for mask in tables:
        f.write(f"    · exact upper{mask}\n")
    f.write("""  · rintro n ⟨C, hm, hb, hs, hr⟩
    by_contra! h
    exact low ⟨C, hm, hb, by omega, hr⟩

end PEqualNP.Local.Nine

#print axioms PEqualNP.Local.Nine.familyExact
""")
print(f"Replayed {len(tables)} circuits of exactly 11 gates on all {25 * len(tables)} cells.")
