import Ternary.MagnoliaSmallWitness

/-! Record the even witness and its exact frequency, not merely a tail. -/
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

noncomputable def frequency (L : List (Box d)) (t : Nat) :=
  Brant.tally (fun v => test (countAt L v=t))

def Capture (L : List (Box d)) (b A : Nat) : Prop :=
  ∃ t, b<t ∧ t%2=0 ∧ t+anchor b+1≤2*A ∧
    above L b≤width b A*frequency L t ∧ mass L≤A*width b A*frequency L t

theorem narrow (hi : i<width b A) :
    level b (width b A) i+anchor b+1≤2*A := by
  have e := (in_range b hi).2.1
  unfold width at *
  omega

end Ternary.MagnoliaGeneral
