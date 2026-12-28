import Ternary.BarkingowlClose

/-! Pay the one-step deficit at the rank of size four. -/
namespace Ternary.Barkingowl
open Lower Chart
set_option maxHeartbeats 2910000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
open Fishowl
theorem star (p : FlareCut.Balanced L) (h : Fills L U) {t : Fin (d+1) → Nat}
    (w : Order L (Solo L) t)
    {a : Fin (d+1)} (s : Bottom (Solo L) t a)
    (b : 2^d≤(singles L a).length+(singles U a).length+2) :
    Enough L U 0 := by
  have y (u : Fin 3) : Enough (restrictList L a u) (restrictList U a u) 0 :=
    (stages d).plain _ _ (LimeProfile.fixed p a u) (after w s (child_fixed _ _ _))
      0 (by decide) (fixed_check (fills_zero h) a u)
  by_cases r : Tri L a
  · have z : Enough (singles L a) (singles U a) 3 := by
      have : live (singles L a)≤1 := by unfold live;split <;> decide
      unfold Enough;omega
    apply settle a y z
    have := reach_all r s.1
    have : live L≤1 := by unfold live;split <;> decide
    omega
  have z := (stages d).plain _ _ (LimeFree.evenSingles p a)
    (after w s (child_free _ _)) 0 (by decide) (fresh p (each (fills_zero h) a) r)
  apply settle a y z
  have := reach_base L a;omega

theorem arrange (p : FlareCut.Balanced A) (m : Fills A M)
    (r : Scheme A (Solo A)) : Enough A M 0 := by
  obtain ⟨t,h⟩ := r
  apply Classical.byContradiction;intro b
  have g : Series A := by
    refine ⟨t,plan h ?_⟩
    intro i j k l q a e c v
    let f := pick i j k l
    have w (z) : Bottom (Solo A) t (f z) := by
      unfold f pick;split
      · exact a
      split
      · exact e
      split
      · exact c
      exact v
    cases d with
    | zero => exact Fin.elim0 i
    | succ d =>
      have y := closed_four p m h (pick_inj q) w
      obtain ⟨z,u⟩ := exit_price y
      exact b (star p m h (w z) u)
  exact b (series_floor p g m)

end Ternary.Barkingowl
