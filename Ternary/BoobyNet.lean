import Ternary.SandgrousePrice

/-! Entropy on partial support, including the zero-bit rows. -/
namespace Ternary.Booby
open Lower Chart
set_option maxHeartbeats 4490000
set_option maxRecDepth 4496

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
open Tuftedduck
/-- The matched pairs can still be subtracted when the desired bit is zero. -/
theorem net (h : CometCore.Twice L) (x : Window d) :
    6*CometCore.bit L x+4*duos L (Riverchat.matched x)≤total L (raw x) := by
  have t := Tuftedduck.transfer h x (raw x) (fun b c q => congrArg Lower.cost
    (Riverchat.same_mass (y:=x) (x:=x) (fun _ => Nat.le_refl _) q))
  rw [at_two (by intro b u;rw [raw,u];rfl)] at t
  by_cases v : CometCore.bit L x=0
  · omega
  have a : total L (kept L x (vol x)) % 4=2 := by
    have s := smaller (x:=x) (y:=x) h (fun _ => Nat.le_refl _)
    rw [at_two (fun _ u => u)] at s
    have := CometCore.even h x
    unfold CometCore.bit at v
    omega
  have e := Lower.local_bound L _ a (slice_test h x)
  have r : total L (fun b => Lower.cost (kept L x (vol x) b)) ≤ total L (kept L x (raw x)) := by
    apply total_le
    intro b m
    have := weight_bit h x m
    rcases (show keep L x b=0 ∨ keep L x b=1 by omega) with z|z
    · simp [kept,z,Lower.cost]
    simp [kept,raw,z]
  have : CometCore.bit L x≤1 := by unfold CometCore.bit;omega
  omega

theorem census_net (h : CometCore.Twice L) (P Q : Nat) :
    6*census P Q (CometCore.bit L)+4*census P Q (fun x => duos L (Riverchat.matched x))≤
      total L (fun b => Lower.weight P Q d (pairs b)) := by
  have t := census_mono P Q (net h)
  rw [census_add,census_mul,census_mul,census_total P Q L raw] at t
  simpa only [raw,per_box] using t

theorem weighted (h : CometCore.Twice L) :
    6*CometCore.weight L≤3*(2^d*L.length)+duos L entropy+duos L penalty := by
  have t := census_net h 1 1
  rw [allPairs,raw_sum,Nat.mul_add,Nat.mul_left_comm (2^d) 3] at t
  have e := identity_sum L
  rw [Scaup.accounting h] at e
  change 6*CometCore.weight L+4*duos L N2≤_ at t
  omega

end Ternary.Booby
