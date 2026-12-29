import Ternary.GreenfinchSlopes

/-! Combine the open estimate with the pure tariff and count cancellations. -/
namespace Ternary.Greenfinch
open Lower Chart
set_option maxHeartbeats 4680000
set_option maxRecDepth 4686

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Millbird
theorem separated (h : CometCore.Twice L) (s : Ploverling.Split L A B)
    (u : AllOpen A) (v : Booby.Pure B) :
    2520*CometCore.weight L+5040*overlapCost A B+280*Greenthroat.residual A+
        2^d*closed gain L ≤
      2^d*(1080*L.length+568*CometInd.edges L+32*closed Pinefinch.tri L) := by
  have w := Needletail.open_support (s.left h) u
  have z := pure (s.rev.left h) v
  have t := s.account h
  rw [s.size,s.edges,at_split s u v,at_split s u v]
  grind

theorem general (h : CometCore.Twice L) :
    2520*CometCore.weight L+2^d*closed gain L ≤
      2^d*(1080*L.length+568*CometInd.edges L+32*closed Pinefinch.tri L) := by
  obtain ⟨A,B,s,u,v⟩ := Ploverling.by_status L
  have := separated h s u v
  omega

theorem mixed (h : DawnMix.Mixed A M) :
    2^d*(2520*2^d+closed gain A)+5040*Pipipi.maskPairs M ≤
      2^d*(1080*A.length+568*CometInd.edges A+32*closed Pinefinch.tri A+2520*M.length) := by
  have := Pipipi.account h
  have := general (Pipipi.ordinary h)
  grind

theorem shortage (h : DawnMix.Mixed A M) (u : A.length+M.length+k≤2^d) :
    1440*A.length+2520*k+closed gain A ≤
      568*CometInd.edges A+32*closed Pinefinch.tri A := by
  have g : 2520*2^d+closed gain A ≤
      1080*A.length+568*CometInd.edges A+32*closed Pinefinch.tri A+2520*M.length := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
    have := mixed h
    omega
  omega

end Ternary.Greenfinch
