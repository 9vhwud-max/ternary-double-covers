import Ternary.WaterdoveOrbit

/-! Exact minimum among invariant covers. -/
namespace Ternary.Waterdove
open Cycle Lift
set_option maxHeartbeats 6720000
set_option maxRecDepth 6726

open Rustywing Amberwing Gliderwing
variable {d : Nat} {a : Hue}

def doubled (a b : Hue) (d : Nat) := cuts a d ++ cuts b d

theorem size_two (a b : Hue) (d : Nat) : (doubled a b d).length = 2*2^d := by
  rw [doubled,List.length_append,Gliderwing.size,Gliderwing.size,Nat.two_mul]

theorem cover_two (a b : Hue) (d : Nat) : Double (doubled a b d) := by
  intro x
  rw [doubled,count_join,Gliderwing.unit,Gliderwing.unit]

theorem invariant_two (a b : Hue) (d : Nat) : Symmetric (rows (doubled a b d)) := by
  intro x y z
  have e : rows (doubled a b d) = rows (cuts a d) ++ rows (cuts b d) := by
    simp only [doubled,rows,List.map_append]
  rw [e,List.count_append,List.count_append,invariant a d x y z,invariant b d x y z]

theorem optimum (d : Nat) (w : 6 ≤ d) :
    (∀ A : List (Box d), Double A → Symmetric (rows A) → 2*2^d ≤ A.length) ∧
    ∃ A : List (Box d), Double A ∧ Symmetric (rows A) ∧ A.length=2*2^d :=
  ⟨fun _ x y => Cloudlark.lower w x y,
    doubled 0 0 d,cover_two _ _ _,invariant_two _ _ _,size_two _ _ _⟩

end Ternary.Waterdove
