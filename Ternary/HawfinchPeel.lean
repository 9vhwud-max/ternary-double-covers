import Ternary.HawfinchLevel

/-! Remove low-price directions before starting the point allowance. -/
namespace Ternary.Hawfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

def Strong (d : Nat) :=
  ∀ A M : List (Box d), FlareCut.Balanced A → ¬Obstruction A (Rich A) →
    Fills A M → Enough A M 0

theorem peel_cost (ih : Strong d) (p : FlareCut.Balanced L)
    (s : ¬Obstruction L (Rich L)) (h : Fills L U) (i : Fin (d+1)) (v : Fin 3) :
    Enough (singles L i) (singles U i) (pop L i v) := by
  have a := ih _ _ (LimeFree.evenSingles p i) (price_child (child_free L i) s)
    (Umbra.glue p h i v)
  unfold Enough at *
  rw [List.length_append,LimeFree.hueSize] at a
  rw [pop_hue]
  omega

theorem use_rich (s : ¬Obstruction A (Rich A)) :
    ¬Obstruction A (Solo A) ∨ ∃ i, Solo A i ∧ ∃ v, pop A i v≤3 := by
  apply Classical.or_iff_not_imp_right.mpr
  intro hn ho
  obtain ⟨n,V,f,r,fr,k,t⟩ := ho
  apply s
  refine ⟨n,V,f,r,fr,k,fun i hi => ⟨t i hi,?_⟩⟩
  intro v
  have hx : ¬pop A (f i) v≤3 := fun e => hn ⟨f i,t i hi,v,e⟩
  omega

theorem peel (ih : Strong d) : Strong (d+1) := by
  intro L U p s h
  rcases use_rich s with g|⟨i,m,v,hv⟩
  · exact without_knot p g h
  have y (u) := ih _ _ (LimeProfile.fixed p i u)
    (price_child (child_fixed L i u) s)
    (show Fills (restrictList L i u) (restrictList U i u) from
      fun x => pay_fixed L U i u x (h _))
  by_cases t : Tri L i
  · apply settle i y (peel_cost ih p s h i v)
    have := reach_all t m
    have : live L≤1 := by unfold live;split <;> decide
    omega
  obtain ⟨w,hw⟩ := no_hue t
  apply settle i y (peel_cost ih p s h i w)
  have := reach_base L i
  omega

theorem strong (d : Nat) : Strong d := by
  induction d with
  | zero =>
    intro A M p _ h
    exact at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h)
  | succ d ih => exact peel ih

theorem extract (h : Mixed A M) (hp : A ≠ []) (hn : A.length+M.length≤2^d) :
    Obstruction A (Rich A) := by
  apply Classical.byContradiction
  intro s
  have z := strong d _ _ (fun x => by have := h x; omega) s (Quartz.fills h)
  simp [Enough,live,hp] at z
  omega

end Ternary.Hawfinch
