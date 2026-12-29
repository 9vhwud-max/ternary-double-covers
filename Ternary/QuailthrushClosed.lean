import Ternary.PinefinchSaving

/-! Exact transfer of closed-class prices from a physically disjoint part. -/
namespace Ternary.Quailthrush
open Lower Chart
set_option maxHeartbeats 4540000
set_option maxRecDepth 4546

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
noncomputable def closedAt (f : Nat → Nat) (L : List (Box d)) (b : Box d) :=
  if OpenClass L b then 0 else f (Pochard.size L b-1)

noncomputable def closed (f : Nat → Nat) (L : List (Box d)) :=
  total L (closedAt f L)

theorem internal (g : Booby.Pure L) (u : b∈L) :
    ¬OpenClass L b ∧ Pochard.size L b=total L (adj b) := by
  constructor
  · rintro ⟨a,v,_,c,w,e,t⟩
    exact e (g a v c w t)
  have z (c : Box d) (v : c∈L) : memberOf b c=adj b c := by
    by_cases t : live b c
    · simp [memberOf,g b u c v t,adj,t]
    have x : key b≠key c := fun f => t (clique f)
    simp [memberOf,x,adj,t]
  exact Sittella.sum_eq z

theorem at_split (s : Ploverling.Split L A B) (u : AllOpen A)
    (v : Booby.Pure B) (f : Nat → Nat) :
    closed f L=Pinefinch.tallyOf f B := by
  have a (b) (i : b∈A) : closedAt f L b=0 := by
    simp [closedAt,(s.is_open i).mpr (u b i)]
  have b (b) (i : b∈B) : closedAt f L b=f (Shorelark.degree B b) := by
    obtain ⟨j,k⟩ := internal v i
    rw [closedAt,s.rev.class_size i,s.rev.is_open i,ite_eq_right j,k,Shorelark.degree]
  rw [closed,s.sum,Sittella.sum_eq a,total_const,Nat.zero_mul,Nat.zero_add,Sittella.sum_eq b]
  rfl

end Ternary.Quailthrush
