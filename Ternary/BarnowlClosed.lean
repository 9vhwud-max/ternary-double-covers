import Ternary.BarnowlTail

/-! Extract an entire closed class as a physical component. -/
namespace Ternary.Barnowl
open Lower Chart
set_option maxHeartbeats 4570000
set_option maxRecDepth 4576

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
theorem extract (u : b∈L) (y : ¬OpenClass L b) :
    ∃ A C, Ploverling.Split L A C ∧ b∈A ∧ A.length=Pochard.size L b := by
  obtain ⟨A,C,w,t,j⟩ := Ploverling.divide (fun c => key b=key c) L
  have g : Ploverling.Split L A C := by
    refine ⟨w,?_⟩
    intro a r c s z
    exact y ⟨a,w.mem_iff.mpr (List.mem_append.mpr (.inl r)),t a r,
      c,w.mem_iff.mpr (List.mem_append.mpr (.inr s)),fun e => j c s ((t a r).trans e),z⟩
  have v := (g.cases_mem u).resolve_right fun p => j b p rfl
  have f (a) (p : a∈A) : memberOf b a=1 := by simp [memberOf,t a p]
  refine ⟨A,C,g,v,?_⟩
  rw [g.class_size v,Pochard.size,Sittella.sum_eq f,total_const,Nat.one_mul]

theorem large (h : DawnMix.Mixed L M) (z : Reduced L M)
    (u : b∈L) (y : ¬OpenClass L b) : 5≤Pochard.size L b := by
  obtain ⟨A,C,s,v,e⟩ := extract u y
  rw [←e]
  exact at_least_five h z s (List.length_pos_of_mem v)

theorem none_three (h : DawnMix.Mixed L M) (z : Reduced L M) : NoThree L := by
  intro b u y
  have := large h z u y
  omega

end Ternary.Barnowl
