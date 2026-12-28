import Ternary.TreecreeperStrict

/-! Assigned coordinates do not point to a free axis. Only free mixed axes need a triple ranking. -/
namespace Ternary.Broadbill
open Lower Chart
set_option maxHeartbeats 2870000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
def SpareAxes (A : List (Box d)) (X : Path (Fin d)) (i : Fin d) :=
  Solo A i ∧ Free X i

structure Sealed (A : List (Box d)) (X : Path (Fin d)) : Prop where
  even : FlareCut.Balanced A
  closed : ∀ i, ¬Free X i → ∀ j, Free X j → ¬Joint A i j
  plan : ∃ f, Plan A (SpareAxes A X) f

def Matched (A M : List (Box d)) (X : Path (Fin d)) :=
  ∀ w, Along X w → Paid A M w

def Outer (A M : List (Box d)) (X : Path (Fin d)) :=
  ∀ w, Along X w → External X w → Paid A M w

structure Thread (A B : List (Box d)) (X : Path (Fin d)) : Prop where
  clear : ∀ x, Along X x → External X x → Active.count B x%2=0
  enters : ∀ x, Along X x → Active.count B x%2=1 → 0<Active.count A x
  used : ∃ x, Along X x ∧ Active.count B x%2=1

theorem inherited_axis (i : Fin d) (e : ¬Free X i) (j : Fin (d+1)) (u : Cut) :
    ¬Free ((j,u)::relabel (old j) X) (old j i) := by
  intro h
  apply e
  intro z
  apply h
  simp only [List.map_cons,List.mem_cons,relabel_axes]
  exact .inr (List.mem_map.mpr ⟨i,z,rfl⟩)

theorem first_closed (r : Sealed L ((j,u)::relabel (old j) X)) (k : Fin d)
    (a : Free X k) : ¬Joint L j (old j k) :=
  r.closed j (by simp [Free]) _ (lift_free a _ _)

theorem drop (r : Sealed L ((j,u)::relabel (old j) X)) :
    Sealed (takeCut L j u) X := by
  have c := take_child L j u
  obtain ⟨f,g⟩ := r.plan
  refine ⟨take_even r.even _ _,?_,_,plan_down c g ?_⟩
  · intro i hi k hk z
    exact r.closed _ (inherited_axis i hi j u) _ (lift_free hk j u) (joint_old c z)
  intro i y
  exact ⟨solo_old c y.1,lift_free y.2 j u⟩

theorem preserves (r : Sealed L ((j,u)::relabel (old j) X))
    (g : Outer L U ((j,u)::relabel (old j) X)) :
    Outer (takeCut L j u) (takeCut U j u) X := by
  rintro w t ⟨k,f,y⟩
  have a := g _ (lift_along t j u) ⟨old j k,lift_free f j u,(old_window _ _ _ _).trans y⟩
  cases u with
  | some v => exact pay_fixed L U j v w a
  | none =>
    apply Classical.byContradiction
    intro b
    exact first_closed r k f ((loss r.even j w a b).2 k y)

end Ternary.Broadbill
