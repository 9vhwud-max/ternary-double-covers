import Ternary.GyrfalconCharge

/-! The uncharged rows preserve both coherence and a common star. -/
namespace Ternary.Gyrfalcon
open Lower Chart
set_option maxHeartbeats 3940000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}
theorem coherent_at (h : CometCore.Twice L) (u : a∈L) (v : b∈L) (p : Box d) :
    Coherent (plan a b) (Target L a b) (Charge L a b) (Apex L a b p) := by
  rintro z f x y i j ⟨k,n⟩ ⟨l,m⟩ r
  obtain ⟨c,w⟩ := link h m u v l
  have d := near_mark i k
  have e : c=p := by
    rcases free f d with t|t
    · obtain ⟨a,g⟩ := link h t u v d
      exact (agree_near g j w).trans (agree_near g i r).symm
    exact Classical.byContradiction fun q =>
      t.2 ⟨c,p,⟨y,j,m,w⟩,⟨x,i,n,r⟩,q⟩
  subst c
  exact w

theorem reached (h : CometCore.Twice L) (u : a∈L) (v : b∈L)
    (j : Reach (plan a b) (Target L a b) (Charge L a b) (Apex L a b p) x) :
    Remnant a b p x := by
  obtain ⟨f,y,l,⟨k,n⟩,w⟩ := j
  have d := near_mark l k
  refine ⟨d,?_⟩
  rcases free f d with t|t
  · obtain ⟨c,g⟩ := link h t u v d
    have := agree_near g l w
    subst c
    exact .inl g.2.2.2.2.2.2.1.2.1
  obtain ⟨A,q⟩ := front u v w.2.2.2.1
  obtain ⟨c,r,s,z⟩ := cycle_at h t.1 q d
  exact (forward h t.1 z n w l).agree w.2.2.2.2.2.2.1

end Ternary.Gyrfalcon
