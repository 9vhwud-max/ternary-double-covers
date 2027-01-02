import Ternary.PetuniaPairingEither

/-! A residual bit has capacity one in the remaining list. -/
namespace Ternary.PetuniaPairing
open Cycle Lift
set_option maxHeartbeats 22430000
set_option maxRecDepth 22436

open Lower Chart
open NerineEvent NerineRegion NerineBudget NerineBalance NerineSift
open NerinePaths NerineUniform NerineSupport NerineFault NerineParity
variable {α : Type} {X : List α} {x y z : α} {k n m : Nat}
variable {P Q R S T U V B G H L : List (α → Bool)}
variable {p q r s t : α → Bool}
open PeonyRead PeonySafe PeonyOrigin PeonyExtend PeonyMaximal PeonySplit
open PeonyTop PeonyCap PeonyWings PeonyGatepost PeonyRight PeonyHeld
open PeonyCode PeonySale PeonyBills PeonyTwo PeonyOverall
variable {D E F : List (Entry α)} {a b c d e f : Entry α}
open PetuniaThin
open PetuniaPair
open PetuniaContext
open PetuniaBase
theorem pressure (h : Near a b D) (q : α → Bool) :
    (arms D q).length≤1 := by
  by_cases v : (arms D q).length=0
  · omega
  obtain ⟨d,w,t⟩ := List.length_filter_pos_iff.mp
    (show 0<(D.filter (fun a => has a.arm q)).length from Nat.pos_of_ne_zero v)
  rcases either h w (present.mp t) with x | x
  · exact left_load h x
  exact left_load (exchange h) x

end Ternary.PetuniaPairing
