import Ternary.JackdawPivot

/-! Remove light coordinates while retaining the order on the rich ones. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

def Stable (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → Ranked A → Fills A M → Enough A M 0

theorem pay_small (ih : Stable d) (p : FlareCut.Balanced L) (q : Ranked L)
    (h : Fills L U) (i : Fin (d+1)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v) := by
  have z := ih _ _ (LimeFree.evenSingles p i) (descend_ranked (child_free L i) q)
    (Umbra.glue p h i v)
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at z
  rw [pop_hue];omega

theorem raise_ranked (ih : Stable d) : Stable (d+1) := by
  intro L U p q h
  rcases series_or_light q with n|⟨i,s,v,hv⟩
  · exact series_floor p n h
  have y (j) : Enough (restrictList L i j) (restrictList U i j) 0 :=
    ih _ _ (LimeProfile.fixed p i j) (descend_ranked (child_fixed L i j) q)
      (fun x => pay_fixed L U i j x (h _))
  by_cases t : Tri L i
  · apply settle i y (pay_small ih p q h i v)
    have := reach_all t s
    have : live L ≤ 1 := by unfold live;split <;> decide
    omega
  obtain ⟨u,hu⟩ := no_hue t
  apply settle i y (pay_small ih p q h i u)
  have := reach_base L i
  omega

end Ternary.Jackdaw
