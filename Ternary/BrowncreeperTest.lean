import Ternary.BrushbirdNumbers

/-! Pressure is precisely odd edge multiplicity on an unmarked starred line. -/
namespace Ternary.Browncreeper
open Lower Chart
set_option maxHeartbeats 3490000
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
open Broadbill Fernbird
open Weka
variable {i : Fin d} {x : Window d}
theorem unitCount (L : List (Box d)) (x : Window d) :
    (units L x).length = Active.count L x := by
  have e {n : Nat} (x : Window n) (b : Box n) : vol x b=1 ↔ oddHit x b=1 := by
    unfold oddHit
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [vol]
      rcases overlap_cases x.1 b.1 with t|t|t <;> rw [t]
      · simp
      · rw [Nat.one_mul];exact ih x.2 b.2
      omega
  induction L with
  | nil => rfl
  | cons b L ih =>
    rcases (show oddHit x b=0 ∨ oddHit x b=1 by unfold oddHit;omega) with z|z <;>
      simp [units,Active.count,e,z,Nat.add_comm] at ih ⊢ <;> exact ih

theorem empty_test : Active.count A x=0 ↔ units A x=[] := by
  rw [← unitCount,List.length_eq_zero_iff]

theorem fan_edges (hz : units A x=[]) (hi : axis x i=none)
    (y : Cut → Window d) (e : ∀ u, axis (y u) i=u)
    (b : ∀ u k, k≠i → axis (y u) k=axis x k) :
    Greylag.four (fun u => Active.count A (y u))=2*(edges A x i).length := by
  have hn : y none=x := by
    apply Weka.equality
    intro k
    by_cases t : k=i
    · subst k;rw [e,hi]
    exact b _ _ t
  have hs (v : Fin 3) : y (some v)=Chart.child x i v := by
    apply Weka.equality
    intro k
    unfold Chart.child
    by_cases t : k=i
    · subst k;rw [e,axis_put_self]
    rw [b _ _ t,axis_put_other _ _ _ _ (Ne.symm t)]
  simp only [Greylag.four,hn,hs,←unitCount,child_edges A x hz i hi,hz,
    List.length_nil,Nat.add_zero]
  exact deg_sum (edges A x i) i (edge_pair A x i)

theorem edge_test (z : Active.count A x=0) (hi : axis x i=none) :
    Pressure A i x ↔ (edges A x i).length%2=1 := by
  have hz := empty_test.mp z
  constructor
  · rintro ⟨_,_,y,e,b,t⟩
    rw [fan_edges hz hi y e b] at t
    omega
  intro h
  refine ⟨hi,z,fun u => put x i u,fun u => axis_put_self _ _ _,fun u k n =>
    axis_put_other _ _ _ _ (Ne.symm n),?_⟩
  rw [fan_edges hz hi _ (fun u => axis_put_self _ _ _) (fun u k n => axis_put_other _ _ _ _ (Ne.symm n))]
  omega

end Ternary.Browncreeper
