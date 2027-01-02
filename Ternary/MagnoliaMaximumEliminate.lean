import Ternary.MagnoliaBoundsBounded

/-! Cancel the length charge while retaining all the reserve. -/
namespace Ternary.MagnoliaMaximum
open Cycle Lift
set_option maxHeartbeats 20370000
set_option maxRecDepth 20376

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

theorem eliminate (len : M≤A*t) (e : price b (width b A)*t+u ≤
    M+width b A*(width b A+1)*H) :
    (width b A+1)*t+u ≤ width b A*(width b A+1)*H := by
  have w := Nat.mul_le_mul_right t (show A+(width b A+1)≤price b (width b A) by
    have r := room b A
    unfold MagnoliaCompact.price
    omega)
  rw [Nat.add_mul] at w
  omega

end Ternary.MagnoliaMaximum
