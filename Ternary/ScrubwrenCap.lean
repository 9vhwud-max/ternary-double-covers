import Ternary.ScrubwrenQuiet

/-! Cap the double toll by both visibility and the signed bound. -/
namespace Ternary.Scrubwren
open Lower Chart
set_option maxHeartbeats 3810000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail Duskywing Triller DawnCut
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
noncomputable def toll (L : List (Box d)) (x : Window d) (b c : Box d) :=
  if Scarce L x then silent x b c else 0

def cap (b c : Box d) (units : Nat) := min units (2*shadow b c)

theorem half_toll (h : Double L) (u : b∈L) (v : c∈L) :
    2*census 1 1 (fun x => toll L x b c)≤cap b c (2^d*adj b c) := by
  have s (x : Window d) : toll L x b c≤ind (Quiet L b c) x := by
    by_cases p : Scarce L x
    · by_cases z : silent x b c=0
      · simp [toll,p,z]
      simp [toll,p,(fact z).1,ind,quiet p u v z]
    simp [toll,p]
  have r (x : Window d) : toll L x b c≤silent x b c := by unfold toll;split <;> omega
  have a := census_mono 1 1 s
  have t := census_mono 1 1 r
  have := quiet_half h b c
  unfold cap shadow
  omega

end Ternary.Scrubwren
