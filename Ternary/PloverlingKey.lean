import Ternary.PloverlingAccount

/-! A key and all of its mixed contacts stay in the same part. -/
namespace Ternary.Ploverling
open Lower Chart
set_option maxHeartbeats 4510000
set_option maxRecDepth 4516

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
theorem Split.sub (g : Split L A B) (u : b∈A) : b∈L :=
  g.perm.mem_iff.mpr (List.mem_append.mpr (.inl u))

theorem Split.cases_mem (g : Split L A B) (u : b∈L) : b∈A ∨ b∈B :=
  List.mem_append.mp (g.perm.mem_iff.mp u)

theorem Split.restrict (g : Split L A B) (u : b∈A) (v : c∈L) (f : live b c) : c∈A :=
  (g.cases_mem v).resolve_right (fun z => g.sep b u c z f)

theorem Split.class_size (g : Split L A B) (u : b∈A) :
    Pochard.size L b=Pochard.size A b := by
  have z (c) (v : c∈B) : memberOf b c=0 := by
    have t : key b≠key c := fun i => g.sep b u c v (clique i)
    simp [memberOf,t]
  rw [Pochard.size,Pochard.size,g.sum,Sittella.sum_eq z,total_const,Nat.zero_mul,Nat.add_zero]

theorem Split.is_open (g : Split L A B) (u : a∈A) : OpenClass L a ↔ OpenClass A a := by
  constructor
  · rintro ⟨b,v,e,c,w,z,t⟩
    have i := g.restrict u v (clique e)
    exact ⟨b,i,e,c,g.restrict i w t,z,t⟩
  rintro ⟨b,v,e,c,w,z,t⟩
  exact ⟨b,g.sub v,e,c,g.sub w,z,t⟩

end Ternary.Ploverling
