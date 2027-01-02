import Ternary.MagnoliaDepthStage

/-! A fixed number of disjoint frequency intervals in every sufficiently large short cover. -/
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

theorem simultaneous (h : Double L) (len : d*L.length≤a*2^d)
    (hn : rung a n≤d) (i : Nat) (hi : i<n) :
    ∃ t, rung a i<t ∧ t<rung a (i+1) ∧ t%2=0 ∧
      4*(2^d*L.length)≤(rung a n)^2*frequency L t := by
  have e := ordered a (show i+1≤n from hi)
  obtain ⟨t,lo,up,hp,p⟩ := within h len (Nat.le_trans e hn)
  have hm : mass L=2^d*L.length := pure_count L
  rw [hm] at p
  exact ⟨t,lo,up,hp,Nat.le_trans p (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left e _))⟩

end Ternary.MagnoliaDepth
