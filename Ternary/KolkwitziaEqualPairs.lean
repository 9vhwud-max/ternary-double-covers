import Ternary.KolkwitziaSquareColour

/-! Count the square of a restricted mass as ordered pairs. -/
namespace Ternary.KolkwitziaEqual
open Cycle Lift
set_option maxHeartbeats 19340000
set_option maxRecDepth 19346

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare

noncomputable def over (X : List α) (V : α → Prop) (f : α → α → Nat) :=
  total X (fun z => test (V z)*total X (fun w => test (V w)*f z w))

theorem over_const (X : List α) (V : α → Prop) (a : Nat) :
    over X V (fun _ _ => a) = a*(total X (fun z => test (V z)))^2 := by
  have t (b : Nat) : total X (fun i => test (V i)*b)=b*total X (fun i => test (V i)) := by
    simp only [Nat.mul_comm (test _),total_scale]
  rw [over,t,t,Nat.pow_two,Nat.mul_assoc]

end Ternary.KolkwitziaEqual
