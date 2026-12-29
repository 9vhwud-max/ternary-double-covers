import Ternary.TuftedduckResidue

/-! The elementary estimate with an extra four units per coincident two-point trace. -/
namespace Ternary.Tuftedduck
open Lower Chart
set_option maxHeartbeats 3840000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem net (h : Double L) (x : Window d) :
    6+4*duos L (matched x)≤total L (raw x) := by
  have e := local_bound L _ (start h x) (slice_test (Sandgrouse.partial_of_full h) x)
  have t := transfer (Sandgrouse.partial_of_full h) x (raw x) (fun b c q => congrArg Lower.cost
    (same_mass (y:=x) (x:=x) (fun _ => Nat.le_refl _) q))
  rw [at_two (by intro b u;rw [raw,u];rfl)] at t
  have r : total L (fun b => Lower.cost (kept L x (vol x) b)) ≤ total L (kept L x (raw x)) := by
    apply total_le
    intro b m
    have := weight_bit (Sandgrouse.partial_of_full h) x m
    rcases (show keep L x b=0 ∨ keep L x b=1 by omega) with z|z
    · simp [kept,z,Lower.cost]
    simp [kept,raw,z]
  omega

theorem census_matched (h : Double L) (P Q : Nat) :
    6*(P+3*Q)^d+4*census P Q (fun x => duos L (matched x))≤
      total L (fun b => Lower.weight P Q d (pairs b)) := by
  have t := census_mono P Q (net h)
  rw [census_add,census_const,census_mul,census_total P Q L raw] at t
  simpa only [raw,per_box] using t

end Ternary.Tuftedduck
