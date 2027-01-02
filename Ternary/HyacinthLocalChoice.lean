import Ternary.HyacinthLocalHigh

/-! At every regular window failure forces a chargeable edge. -/
namespace Ternary.HyacinthLocal
open Cycle Lift
set_option maxHeartbeats 18490000
set_option maxRecDepth 18496

open Lower Chart FuchsiaRule
open HyacinthScale HyacinthAtom HyacinthProfile HyacinthIntegral
open HyacinthRow HyacinthPopulation
open FuchsiaTransfer (CoMarks)
open FuchsiaSelect (flag)
open GentianVolume (volume)
variable {n q m Y Z H R t a l : Nat} {v : Bool} {α : Type}
variable {g : Box n → Box n → Bool} {B C : Box n} {A : List (Box n)} {x : Window n}
open HyacinthVertex
open HyacinthIncident
open HyacinthReceipt
open HyacinthSampling
open GentianChannels (span)
open GentianZone (within)
open GentianVariance (singles)
open HyacinthSelective
open HyacinthCharter
open HyacinthPrice
open HyacinthSieve
open GentianMarks (Trigger)
open FuchsiaSpread
open FuchsiaBasis (K)
variable {h : Nat}
open HyacinthUnion
open HyacinthSuppress
open FuchsiaRadius (Rim level)
open FuchsiaEscape (Simultaneous Strong)
open GentianTailwind (Separation)
theorem choice (s : Simultaneous A x) (w : ¬Event (link true n (560*K) t) A x) :
    Separation t A x := by
  intro B u C c b d k e
  apply Nat.lt_of_not_le
  intro z
  exact w ⟨B,u,C,c,b,d,force (s B u C c b d k) e k z⟩

end Ternary.HyacinthLocal
