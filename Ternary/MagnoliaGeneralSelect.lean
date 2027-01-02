import Ternary.MagnoliaGeneralCapture

/-! Pass from an arbitrary tail budget to one common even mark count. -/
namespace Ternary.MagnoliaGeneral
open Cycle Lift
set_option maxHeartbeats 20390000
set_option maxRecDepth 20396

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {d r n a b c N E A H M q F V : Nat} {L : List (Box d)}
open MagnoliaSize MagnoliaHeight MagnoliaTotal MagnoliaMajorant MagnoliaSetup
open MagnoliaTicket
open MagnoliaPayment
open MagnoliaBudget
open MagnoliaCover
open MagnoliaSpread
variable {K i j t u : Nat}
open MagnoliaTrunk
open MagnoliaDensities
open MagnoliaInterval
open MagnoliaRounding
open MagnoliaCompact
open MagnoliaBounds
open MagnoliaMaximum
open MagnoliaSmall

theorem capture (h : Double L) (hd : 0<d) (len : mass L≤A*above L b) :
    Capture L b A := by
  obtain ⟨i,hi,e⟩ := witness h hd len
  obtain ⟨lo,_,p⟩ := in_range b hi
  refine ⟨_,lo,p,narrow hi,e,?_⟩
  rw [Nat.mul_assoc]
  exact Nat.le_trans len (Nat.mul_le_mul_left _ e)

end Ternary.MagnoliaGeneral
