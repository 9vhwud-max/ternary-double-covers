import Ternary.KolkwitziaBridgeExchange

/-! Count all possible pairs before a price is known. -/
namespace Ternary.KolkwitziaBridge
open Cycle Lift
set_option maxHeartbeats 19400000
set_option maxRecDepth 19406

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k t : Nat}
open FreesiaPairs FreesiaScale FreesiaPaint FreesiaDraw FreesiaVector
open FreesiaTable FreesiaMatched FreesiaRecord FreesiaTwins FreesiaCount
open KolkwitziaLookup KolkwitziaScore KolkwitziaSquare
open KolkwitziaEqual
open KolkwitziaCommon
open KolkwitziaWinner
open KolkwitziaEntry
open KolkwitziaRecord
open KolkwitziaLayer

theorem forward_upper (y : List α) (a b : Nat) (f g : α → α → Nat)
    (h : ∀ i j, f i j≤a+b*g i j) :
    forward f y ≤ FreesiaScale.cost y.length*a + b*forward g y := by
  induction y with
  | nil => simp [forward,FreesiaScale.cost]
  | cons i y ih =>
    have h' := total_le y (f i) (fun j => a+b*g i j) (fun j _ => h i j)
    rw [total_plus,total_const,total_scale,Nat.mul_comm a y.length] at h'
    rw [forward,forward,List.length_cons,FreesiaScale.cost]
    rw [Nat.add_mul,Nat.mul_add]
    omega

end Ternary.KolkwitziaBridge
