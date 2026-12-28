import Ternary.BarkingowlCut

/-! Reduce to the ranking on rich axes only. -/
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
theorem retain {i : Fin (d+1)} (r : Child L i A) (w : Scheme L (Rich L)) : Scheme A (Rich A) := by
  obtain ⟨g,h⟩ := w
  exact ⟨_,project r h (fun _ t => rich_old r t)⟩

def Goal (d : Nat) := ∀ A M : List (Box d),
    FlareCut.Balanced A → Fills A M → Scheme A (Rich A) → Enough A M 0

theorem pay (ih : Goal d) (p : FlareCut.Balanced L) (h : Fills L U)
    (w : Scheme L (Rich L)) (i : Fin (d+1)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v) := by
  have z := ih _ _ (LimeFree.evenSingles p i) (Umbra.glue p h i v) (retain (child_free L i) w)
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at z
  rw [pop_hue];omega

theorem lift_goal (ih : Goal d) : Goal (d+1) := by
  intro L U p h w
  by_cases b : ∃ i, Solo L i ∧ ∃ v, pop L i v≤3
  · obtain ⟨i,s,v,hv⟩ := b
    have y (j) : Enough (restrictList L i j) (restrictList U i j) 0 :=
      ih _ _ (LimeProfile.fixed p i j) (fun x => pay_fixed L U i j x (h _))
        (retain (child_fixed L i j) w)
    by_cases t : Tri L i
    · apply settle i y (pay ih p h w i v)
      have := reach_all t s
      have : live L ≤ 1 := by unfold live;split <;> decide
      omega
    obtain ⟨u,hu⟩ := no_hue t
    apply settle i y (pay ih p h w i u)
    have := reach_base L i
    omega
  have e : Rich L = Solo L := by
    funext i;apply propext
    exact ⟨fun t => t.1,
      fun s => ⟨s,fun v => Nat.le_of_not_gt (fun k => b ⟨i,s,v,by omega⟩)⟩⟩
  rw [e] at w
  exact arrange p h w

end Ternary.Barkingowl
