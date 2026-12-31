import Ternary.ReefNumberNet

/-! Two operating inequalities from a single mixed cover. -/
namespace Ternary.ReefNumber
open Cycle Lift
set_option maxHeartbeats 9890000
set_option maxRecDepth 9896

open BraidPly (Family)
open GroveBulk (Portal)
open BraidHold (tree)
open BraidKeys (Mean)
open ReefPair (Coloring)
open Maskedowl (Pack Valid)
open Wrenlet (Built)
open Rubythroat (part mass)
variable {k F A N h i j t d a b r M G : Nat} {X : Family}
open ReefLabels (plan)
variable {L : Nat}
theorem both (m : 0<L) (e : M=G*L) (u : M*b+2^d≤2*L*r) :
    G*b≤2*r ∧ 2^d≤2*L*r := by
  refine ⟨?_,Nat.le_trans (Nat.le_add_left _ _) u⟩
  have j : M*b≤2*L*r := Nat.le_trans (Nat.le_add_right _ _) u
  rw [e,Nat.mul_comm G L,Nat.mul_assoc,Nat.mul_comm 2 L,Nat.mul_assoc] at j
  exact Nat.le_of_mul_le_mul_left j m

def Yield (G L d : Nat) :=
  ∃ r b, Built d r b ∧ G*b≤2*r ∧ 2^d≤2*L*r

theorem priced (c : Coloring X (G*L)) (p : 0<G) (m : 0<L)
    (u : Mean G X.rows) : Yield G L X.board.d := by
  obtain ⟨r,b,w,h⟩ := net c (Nat.mul_pos p m) rfl u
  exact ⟨r,b,w,both m rfl h⟩

end Ternary.ReefNumber
