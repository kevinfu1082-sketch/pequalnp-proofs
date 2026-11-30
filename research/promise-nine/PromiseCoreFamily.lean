import PEqualNP.MetaComplexity.Helpers.FullBorder

namespace PEqualNP.Local.CoreFamily

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.MetaComplexity.OneNot

abbrev Sel := Fin 3 → Fin 5
def bank (s : Sel) := Finset.univ.image s
def rect (t : Nat) (i j : Fin 5) := Nat.testBit t (5*i.val + j.val)
def small (i j : Fin 3) := Nat.testBit 346 (3*i.val + j.val)
def part (t : Nat) (r c : Sel) (i j : Fin 5) :=
  rect t i j && decide (i ∈ bank r) && decide (j ∈ bank c)
def slot (s : Sel) (w offset : Nat) :=
  if w = (s 0).val then offset else if w = (s 1).val then offset+1
  else if w = (s 2).val then offset+2 else 6
def im (r c : Sel) (w : Nat) := if w < 5 then slot r w 0 else slot c (w-5) 3
def wire (r c : Sel) (len k : Nat) :=
  if k < 10 then (if im r c k < 6 then im r c k else 6+len) else 6+(k-10)

def Matches (t : Nat) (r c : Sel) : Prop :=
  (bank r).card = 3 ∧ (bank c).card = 3 ∧
  (∀ i ∈ bank r, ∃ j ∈ bank c, rect t i j = false) ∧
  (∀ j ∈ bank c, ∃ i ∈ bank r, rect t i j = false) ∧
  (∃ i ∈ bank r, ∃ j ∈ bank c, rect t i j = true) ∧
  (∀ i ∉ bank r, ∃ j ∈ bank c, rect t i j = true) ∧
  (∀ j ∉ bank c, ∃ i ∈ bank r, rect t i j = true) ∧
  (∀ i j, part t r c (r i) (c j) = small i j) ∧
  (∀ (i j : Fin 3) (k : Fin 10), (oneEach i j).getD (im r c k.val) false =
    (oneEach (r i) (c j)).getD k.val false)

instance (t : Nat) (r c : Sel) : Decidable (Matches t r c) := by
  unfold Matches; infer_instance

theorem reduce {t : Nat} {r c : Sel} (match_ : Matches t r c) (h : RepSizeAtMost (rect t) 10) :
    RepSizeAtMost small 6 := by
  obtain ⟨nr, nc, mr, mc, hit, xr, xc, cell, tab⟩ := match_
  obtain ⟨s, ⟨C, hm, hs, hr⟩, cost⟩ := PEqualNP.BorderLower.restrictWithSavings
    (rect t) (bank r) (bank c) mr mc hit xr xc h
  let f := wire r c C.gates.length
  let D : Circuit := ⟨C.gates.map (on1_relabel f), f C.output⟩
  refine ⟨D, ?_, ?_, ?_⟩
  · intro g hg
    change g ∈ C.gates.map (on1_relabel f) at hg
    obtain ⟨old, hold, same⟩ := List.mem_map.mp hg
    rw [← same]; simpa [on1_relabel] using hm old hold
  · change (C.gates.map _).length ≤ 6
    rw [List.length_map]; change C.size ≤ 6; omega
  · intro i j
    let v := oneEach i j
    let w := oneEach (r i) (c j)
    have lv : v.length = 6 := by simp [v, oneEach]
    have lw : w.length = 10 := by simp [w, oneEach]
    have sim := on1_relabel_sim f C.gates v w
    rw [lv,lw] at sim
    have base : ∀ k < 10, v.getD (f k) false = w.getD k false := by
      intro k hk
      have eq := tab i j ⟨k,hk⟩
      change v.getD (im r c k) false = w.getD k false at eq
      simp only [f, wire, ite_eq_left hk]
      split
      · exact eq
      · rename_i hn
        rw [List.getD_eq_default _ _ (by omega)]
        rw [← eq, List.getD_eq_default _ _ (by change v.length ≤ _; omega)]
    have sf : ∀ k < 10, f k < 6 ∨ 6+C.gates.length ≤ f k := by
      intro k hk; simp only [f, wire, ite_eq_left hk]; split <;> omega
    have gs : ∀ k < C.gates.length, f (10+k) = 6+k := by intro k _; simp [f,wire]
    have tl : ∀ k, 10+C.gates.length ≤ k → 6+C.gates.length ≤ f k := by
      intro k hk; simp [f,wire,show ¬ k < 10 by omega]; omega
    exact (sim base sf gs tl C.output).trans ((hr (r i) (c j)).trans (cell i j))

def cases : List (Nat × Sel × Sel) :=
  [(20495459, ![3,4,2], ![1,4,2]), (20495789, ![0,2,4], ![1,2,4]),
   (20497891, ![2,4,1], ![1,4,2]), (20497901, ![0,1,4], ![1,2,4]),
   (24618215, ![2,3,4], ![1,3,4]), (24618281, ![0,3,4], ![1,3,4]),
   (24620391, ![1,3,4], ![2,3,4]), (24620395, ![0,3,4], ![2,3,4]),
   (24689961, ![0,2,4], ![1,3,4])]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
theorem matches_all : ∀ x ∈ cases, Matches x.1 x.2.1 x.2.2 := by
  have check : cases.all (fun x => decide (Matches x.1 x.2.1 x.2.2)) = true := by decide +kernel
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp check x hx)

end PEqualNP.Local.CoreFamily
