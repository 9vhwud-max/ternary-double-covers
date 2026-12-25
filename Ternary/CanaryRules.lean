import Ternary.CanaryBank

/-! Sound checks on the labels at all higher prices. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price)
variable {A : List (Box 4)} {i j k l : Fin 4}
def allowed (a b c p : Nat) := decide (a≤2 → b=0 → c=0 → p≠1)

def walls (s : Seat) :=
  let x := s.x
  allowed s.n x.a x.b x.e && allowed s.n x.a x.c x.f &&
  allowed s.n x.a x.d x.g && allowed s.n x.b x.c x.h &&
  allowed s.n x.b x.d x.i && allowed s.n x.c x.d x.j

theorem wall_test (h : Double A) (f : Joint.Frame i j k l) :
    walls (sample A i j k l)=true := by
  have r {i j : Fin 4} (e : i≠j) :
      allowed (C A 0) (Xi A i) (Xi A j) (Xij A i j)=true :=
    decide_eq_true (fun u a b => Wren.no_lone_pair h u e a b)
  obtain ⟨ij,ik,il,jk,jl,kl,_⟩ := f
  simp only [walls,Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨r ij,r ik⟩,r il⟩,r jk⟩,r jl⟩,r kl⟩

def legal (x : Seat) :=
  if bill x=46 then bank.any (alike x) else valid x && walls x

structure Real (x : Seat) : Prop where
  start : ∃ e, bill x=46+8*e
  good : legal x=true

theorem real (h : Double A) (f : Joint.Frame i j k l) :
    Real (sample A i j k l) := by
  refine ⟨scale h f,?_⟩
  unfold legal; split
  · next u => exact List.any_eq_true.mpr ⟨_,list_all h f u,alike_iff.mpr rfl⟩
  exact Bool.and_eq_true_iff.mpr ⟨valid_sample h f,wall_test h f⟩

theorem Real.tight {x : Seat} (h : Real x) (v : bill x=46) : x∈bank := by
  have r := h.good
  simpa [legal,v,List.any_eq_true,alike_iff] using r

end Ternary.Canary
