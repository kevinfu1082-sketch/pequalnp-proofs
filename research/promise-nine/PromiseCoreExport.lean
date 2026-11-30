import PEqualNP.Library.LRAT.PromiseGen

open PEqualNP.Library.LRAT

def main (args : List String) : IO Unit := do
  let f := Link.enc2 6 6 (Promise.gMask 3 3 346) (Promise.repRows 3 3)
  let mx := f.foldl (fun m c => c.foldl (fun a l => max a (l / 2)) m) 0
  let out ← IO.FS.Handle.mk (args.headD "PromiseCore346.cnf") .write
  out.putStrLn s!"p cnf {mx} {f.length}"
  for c in f do
    let lits := c.map fun l => (if l % 2 == 0 then "" else "-") ++ toString (l / 2)
    out.putStrLn (String.intercalate " " lits ++ " 0")
