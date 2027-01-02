import Ternary.KolkwitziaSumShort

/-! Bound the total number of individual successes by the signature cap and the pair charge. -/
namespace Ternary.KolkwitziaSum
open Cycle Lift
set_option maxHeartbeats 19430000
set_option maxRecDepth 19436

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
open KolkwitziaBridge
open KolkwitziaSubset
open KolkwitziaSelect

theorem cap {C : List β} {f : InkAt α β} {x : List α} {P R : List α → Prop}
    (A : List (List α)) (v : Coloured C f) (hx : Fixed x P R f) :
    total x (fun a => test (Aligned R (restrictLabel f a) A)) ≤
    C.length^A.flatten.length + x.length*forward (price P f A) x := by
  by_cases h : C.length^A.flatten.length <
    total x (fun a => test (Aligned R (restrictLabel f a) A))
  · have z := Nat.mul_le_mul_left x.length (force_pay v hx h)
    rw [Nat.mul_one] at z
    have u := total_le x (fun a => test (Aligned R (restrictLabel f a) A))
      (fun _ => 1) (fun _ _ => bit _)
    rw [total_const,Nat.one_mul] at u
    omega
  omega

end Ternary.KolkwitziaSum
