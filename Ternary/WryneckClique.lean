import Ternary.WryneckDrop

/-! Simpliciality is exactly absence of a descending direction. -/
namespace Ternary.Wryneck
open Lower Chart
set_option maxHeartbeats 4700000
set_option maxRecDepth 4706

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
open Quailthrush
open Ploverling
variable {C N : List (Box d)}
open Coucal
open Barnowl
open Whitecap
open Longclaw
open Weaverbird
open Waterpipit
open Beecreeper
open Treefinch
open Honeyguide
open Sunangel
/-- All neighbours of the centre meet one another, including occurrences in its own key. -/
def Simplicial (L : List (Box d)) (b : Box d) :=
  ∀ c∈L, live b c → ∀ a∈L, live b a → live a c

theorem included (e : ¬StepOut b c) (u : live b c)
    (f : ¬StepOut b a) (v : live b a) : live a c := by
  obtain ⟨x,y,_⟩ := projection u e
  obtain ⟨w,z,_⟩ := projection v f
  obtain ⟨p,h⟩ := clique (x.trans w.symm)
  obtain ⟨r,t⟩ := Nat.mul_ne_zero_iff.mp h
  exact ⟨p,Nat.mul_ne_zero (z p t) (y p r)⟩

theorem expanding (q : drops L b=0) (m : c∈L) (u : live b c) : ¬StepOut b c := by
  intro t
  have v : lower b c≤drops L b := member (lower b) m
  rw [lower,ite_eq_left ⟨u,t⟩,q] at v
  contradiction

theorem clique_near (z : drops L b=0) : Simplicial L b :=
  fun _ m u _ n v => included (expanding z m u) u (expanding z n v) v

theorem zero (h : CometCore.Twice L) (u : b∈L) (z : Simplicial L b) : drops L b=0 := by
  have e (c) (m : c∈L) : lower b c=0 := by
    unfold lower
    split
    · next q =>
      obtain ⟨a,y,v,f⟩ := exposed h u m q.1 q.2
      exact False.elim (f (z c m q.1 a y v))
    rfl
  rw [drops,Sittella.sum_eq e,total_const,Nat.zero_mul]

theorem detect (h : CometCore.Twice L) (u : b∈L) :
    Simplicial L b ↔ drops L b=0 := ⟨zero h u,clique_near⟩

theorem simplicial_double (h : CometCore.Twice L) (u : b∈L) (z : Simplicial L b) :
    CometCore.Twice (graft b L) := local_double h (by rw [zero h u z];decide)

end Ternary.Wryneck
