import Ternary.CisticolaSpark

/-! Carry only the tests whose assigned entries match the chosen path. -/
namespace Ternary.Cisticola
open Lower Chart
set_option maxHeartbeats 2790000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {I J : Type} {X Y : Path I} {i : I} {u : Cut} {f : I → Fin d}
def Along (X : Path (Fin d)) (w : Window d) := ∀ e∈X, axis w e.1=e.2
def External (X : Path (Fin d)) (w : Window d) := ∃ i, Free X i ∧ axis w i=none

/-- For strong targets also keep the matching point tests. -/
structure Frame (A M : List (Box d)) (X : Path (Fin d)) (strong : Prop) : Prop where
  even : FlareCut.Balanced A
  pure : ∀ i, Free X i → ¬Solo A i
  keeps : ∀ w, Along X w → strong ∨ External X w → Paid A M w
  quiet : strong → ¬Spark (family id A) X

variable {Z : Path (Fin d)} {j : Fin (d+1)} {strong : Prop}

theorem at_new (x : Window d) (i : Fin (d+1)) (u : Cut) :
    axis (extendAt x i u) i=u := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih x.2 i

theorem lift_along {w : Window d} (e : Along Z w) (j : Fin (d+1)) (u : Cut) :
    Along ((j,u)::relabel (old j) Z) (extendAt w j u) := by
  intro z m
  rcases List.mem_cons.mp m with rfl|v
  · exact at_new _ _ _
  obtain ⟨x,hx,rfl⟩ := relabel_mem.mp v
  exact (old_window _ _ _ _).trans (e _ hx)

theorem lift_free {k : Fin d} (y : Free Z k) (j : Fin (d+1)) (u : Cut) :
    Free ((j,u)::relabel (old j) Z) (old j k) := by
  apply free_more _ (old_ne j k)
  unfold Free;rw [relabel_axes]
  intro r
  obtain ⟨v,hv,t⟩ := List.mem_map.mp r
  exact y (old_inj _ _ _ t ▸ hv)

theorem inherited (h : Frame L U ((j,u)::relabel (old j) Z) strong)
    {w : Window d} (e : Along Z w) (b : strong ∨ External Z w) :
    Paid L U (extendAt w j u) := by
  apply h.keeps _ (lift_along e j u)
  rcases b with a|⟨k,g,t⟩
  · exact .inl a
  exact .inr ⟨old j k,lift_free g _ _,(old_window _ _ _ _).trans t⟩

theorem new_spark {x : Window d} (p : FlareCut.Balanced L)
    (e : Along Z x) (h : Paid L U (KiteFace.star j x))
    (b : ¬Paid (singles L j) (singles U j) x) :
    Spark (family id L) ((j,none)::relabel (old j) Z) := by
  refine ⟨j,List.mem_cons_self,?_⟩
  intro v
  obtain ⟨a,m,r,t⟩ := every_colour p j x h b v
  refine ⟨read id a,⟨a,m,rfl⟩,r,?_⟩
  intro w hw n
  rcases List.mem_cons.mp hw with rfl|q
  · exact (n rfl).elim
  obtain ⟨y,hy,rfl⟩ := relabel_mem.mp q
  have g := mark_test t y.1
  rw [e _ hy,old_box] at g
  exact g

end Ternary.Cisticola
