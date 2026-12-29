import Ternary.VelvetwingWeight

/-! Only marked incidences with another class can supply an odd class count. -/
namespace Ternary.Velvetwing
open Lower Chart
set_option maxHeartbeats 4380000
set_option maxRecDepth 4386

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
theorem parity_pairs (L : List (Box d)) (f : Box d → Box d → Nat) :
    duos L f%2≤duos L (fun b c => f b c%2) := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L j =>
    rw [duos,duos]
    have := totalMod L (f b)
    omega

noncomputable def localFlux (a : Box d) (x : Window d) (b c : Box d) :=
  if key b=key c then 0 else (if key a=key b then 1 else 0)*endMark x b c

noncomputable def memberOf (a b : Box d) := if key a=key b then 1 else 0

theorem crossing_at (a : Box d) (x : Window d) (b c : Box d) :
    (memberOf a b*endMark x b c+memberOf a c*endMark x c b)%2≤
      localFlux a x b c+localFlux a x c b := by
  by_cases t : key b=key c
  · rw [same_end t]
    unfold memberOf
    rw [t]
    omega
  unfold localFlux memberOf
  rw [ite_eq_right t,ite_eq_right (Ne.symm t)]
  omega

theorem flow_at (h : CometCore.Twice L) (a : Box d) (x : Window d) :
    CometInd.charge (memberOf a) L x%2 ≤
      total L (fun b => total L (localFlux a x b)) := by
  rw [Tuftedduck.aggregate L (localFlux a x)]
  unfold CometInd.charge
  rw [←at_window h x (memberOf a)]
  refine Nat.le_trans (parity_pairs L _) ?_
  exact Nat.le_trans (Pinkfoot.duo_le (fun b _ c _ => crossing_at a x b c))
    (Nat.le_add_left _ _)

end Ternary.Velvetwing
