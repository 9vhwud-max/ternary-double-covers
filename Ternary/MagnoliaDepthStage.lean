import Ternary.MagnoliaIndexOrder

/-! Force a frequent even value inside one specified rung interval. -/
namespace Ternary.MagnoliaDepth
open Cycle Lift
set_option maxHeartbeats 20420000
set_option maxRecDepth 20426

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
open MagnoliaGeneral
open MagnoliaTail
open MagnoliaIndex

theorem within (h : Double L) (len : d*L.length≤a*2^d)
    (hd : rung a (i+1)≤d) :
    ∃ t, rung a i<t ∧ t<rung a (i+1) ∧ t%2=0 ∧
      4*mass L≤(rung a (i+1))^2*frequency L t := by
  rw [rung] at hd ⊢
  obtain ⟨t,lo,hp,up,_,e⟩ := common h len (starts a i) (by omega)
  refine ⟨t,lo,by omega,hp,?_⟩
  have f : mass L≤limitAt a (rung a i)^2*frequency L t := by
    rw [Nat.pow_two]
    exact Nat.le_trans e (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  rw [Nat.mul_pow, Nat.mul_assoc]
  exact Nat.mul_le_mul_left 4 f

end Ternary.MagnoliaDepth
