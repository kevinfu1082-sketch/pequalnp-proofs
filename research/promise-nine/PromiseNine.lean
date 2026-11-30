import PromiseCoreFamily
import PromiseCoreCert

namespace PEqualNP.Local.Nine
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Local.CoreFamily

def budget (t s : Nat) := ∃ C : Circuit, Monotone2 C ∧ NestedCover.ReadsBack 10 C ∧
  C.size ≤ s ∧ Represents (rect t) C

theorem noTen {x : Nat × Sel × Sel} (hx : x ∈ cases) : ¬ budget x.1 10 := by
  rintro ⟨C, hm, _, hs, hr⟩
  exact PEqualNP.Local.CoreCert.lower (reduce (matches_all x hx) ⟨C, hm, hs, hr⟩)

def w20495459 : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [10,2]⟩, ⟨.or, [11,4]⟩, ⟨.and, [12,6]⟩, ⟨.or, [7,8]⟩, ⟨.and, [2,14]⟩, ⟨.or, [3,4]⟩, ⟨.and, [16,9]⟩, ⟨.or, [5,13]⟩, ⟨.or, [18,15]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper20495459 : budget 20495459 11 := by
  refine ⟨w20495459, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w20495459]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w20495789 : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.and, [10,6]⟩, ⟨.or, [0,1]⟩, ⟨.or, [12,2]⟩, ⟨.or, [7,8]⟩, ⟨.and, [13,14]⟩, ⟨.or, [3,4]⟩, ⟨.and, [16,9]⟩, ⟨.or, [5,11]⟩, ⟨.or, [18,15]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper20495789 : budget 20495789 11 := by
  refine ⟨w20495789, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w20495789]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w20497891 : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [10,4]⟩, ⟨.and, [11,6]⟩, ⟨.or, [7,8]⟩, ⟨.and, [1,13]⟩, ⟨.or, [2,3]⟩, ⟨.or, [15,4]⟩, ⟨.and, [16,9]⟩, ⟨.or, [5,12]⟩, ⟨.or, [18,14]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper20497891 : budget 20497891 11 := by
  refine ⟨w20497891, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w20497891]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w20497901 : Circuit := ⟨[⟨.or, [1,4]⟩, ⟨.and, [10,6]⟩, ⟨.or, [0,1]⟩, ⟨.or, [7,8]⟩, ⟨.and, [12,13]⟩, ⟨.or, [2,3]⟩, ⟨.or, [15,4]⟩, ⟨.and, [16,9]⟩, ⟨.or, [5,11]⟩, ⟨.or, [18,14]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper20497901 : budget 20497901 11 := by
  refine ⟨w20497901, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w20497901]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w24618215 : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [10,3]⟩, ⟨.or, [11,4]⟩, ⟨.or, [6,7]⟩, ⟨.and, [12,13]⟩, ⟨.or, [2,3]⟩, ⟨.and, [15,8]⟩, ⟨.and, [4,9]⟩, ⟨.or, [5,14]⟩, ⟨.or, [18,16]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper24618215 : budget 24618215 11 := by
  refine ⟨w24618215, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w24618215]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w24618281 : Circuit := ⟨[⟨.or, [3,4]⟩, ⟨.or, [6,7]⟩, ⟨.and, [10,11]⟩, ⟨.or, [0,1]⟩, ⟨.or, [13,2]⟩, ⟨.or, [14,3]⟩, ⟨.and, [15,8]⟩, ⟨.and, [4,9]⟩, ⟨.or, [5,12]⟩, ⟨.or, [18,16]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper24618281 : budget 24618281 11 := by
  refine ⟨w24618281, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w24618281]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w24620391 : Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.or, [0,3]⟩, ⟨.or, [11,4]⟩, ⟨.and, [12,7]⟩, ⟨.or, [1,2]⟩, ⟨.or, [14,3]⟩, ⟨.and, [15,8]⟩, ⟨.and, [4,9]⟩, ⟨.or, [10,13]⟩, ⟨.or, [18,16]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper24620391 : budget 24620391 11 := by
  refine ⟨w24620391, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w24620391]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w24620395 : Circuit := ⟨[⟨.or, [5,6]⟩, ⟨.or, [3,4]⟩, ⟨.and, [11,7]⟩, ⟨.or, [0,1]⟩, ⟨.or, [13,2]⟩, ⟨.or, [14,3]⟩, ⟨.and, [15,8]⟩, ⟨.and, [4,9]⟩, ⟨.or, [10,12]⟩, ⟨.or, [18,16]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper24620395 : budget 24620395 11 := by
  refine ⟨w24620395, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w24620395]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

def w24689961 : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.or, [6,7]⟩, ⟨.and, [10,11]⟩, ⟨.or, [0,1]⟩, ⟨.or, [13,2]⟩, ⟨.and, [14,8]⟩, ⟨.or, [3,4]⟩, ⟨.and, [16,9]⟩, ⟨.or, [5,12]⟩, ⟨.or, [18,15]⟩, ⟨.or, [19,17]⟩], 20⟩

set_option maxRecDepth 8192 in
theorem upper24689961 : budget 24689961 11 := by
  refine ⟨w24689961, ?_, ?_, by decide, ?_⟩
  · simp [Monotone2, w24689961]
  · intro j hj; change j < 11 at hj; interval_cases j <;> decide
  · decide +kernel

theorem familyExact (x : Nat × Sel × Sel) (hx : x ∈ cases) :
    IsLeast {s : Nat | budget x.1 s} 11 := by
  have low := noTen hx
  constructor
  · simp only [cases, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact upper20495459
    · exact upper20495789
    · exact upper20497891
    · exact upper20497901
    · exact upper24618215
    · exact upper24618281
    · exact upper24620391
    · exact upper24620395
    · exact upper24689961
  · rintro n ⟨C, hm, hb, hs, hr⟩
    by_contra! h
    exact low ⟨C, hm, hb, by omega, hr⟩

end PEqualNP.Local.Nine

#print axioms PEqualNP.Local.Nine.familyExact
