import Ternary.HyacinthSieveArbitrary

/-! Directional triggers tested at both endpoints. -/
namespace Ternary.HyacinthUnion
open Cycle Lift
set_option maxHeartbeats 18470000
set_option maxRecDepth 18476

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
def test (v : Bool) (a l t : Nat) (B C : Box n) :=
  decide (0<span v B C ∧ a≤l*span v B C ∧ span (!v) B C≤t)

def link (v : Bool) (a l t : Nat) (B C : Box n) :=
  test v a l t B C && test v a l t C B

theorem linked : link v a l t B C=true ↔
    Trigger v a l t B C ∧ Trigger v a l t C B := by
  simp [link,test,Trigger]

end Ternary.HyacinthUnion
