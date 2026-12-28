import Ternary.RavenSharp

/-! Keep the original signal index when separating low rows. -/
namespace Ternary.Babbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

theorem origin (h : Good S u) :
    ∃ H W : List (List (Box 3)), Legal H ∧ (∀ C∈W, Panel C) ∧
      Railbird.base S u=Railbird.base H bit+Railbird.base W firstBit ∧
      (∀ w, total S (fun a => u a w)=highs H w+lows W w) ∧
      (∀ C∈W, ∃ a∈S, ¬Strong (u a) ∧ u a=firstBit C) := by
  induction S with
  | nil => exact ⟨[],[],by simp [Legal],by simp,rfl,fun _ => rfl,by simp⟩
  | cons a S ih =>
    obtain ⟨H,W,p,q,k,l,m⟩ := ih (fun _ n => h _ (List.mem_cons_of_mem _ n))
    by_cases z : Strong (u a)
    · obtain ⟨C,b,c,e⟩ := z
      refine ⟨C::H,W,?_,q,?_,?_,?_⟩
      · intro D n;rcases List.mem_cons.mp n with rfl|n
        · exact ⟨b,c⟩
        exact p _ n
      · simp only [Railbird.base,total_cons,e] at k ⊢;omega
      · intro w;rw [total_cons,l,e]
        simp only [highs,total_cons,Nat.add_assoc]
      intro D x
      obtain ⟨z,r,y,s⟩ := m D x
      exact ⟨z,List.mem_cons_of_mem _ r,y,s⟩
    obtain ⟨C,b,e⟩ := (h a List.mem_cons_self).resolve_left z
    refine ⟨H,C::W,p,?_,?_,?_,?_⟩
    · intro D n;rcases List.mem_cons.mp n with rfl|n
      · exact b
      exact q _ n
    · simp only [Railbird.base,total_cons,e] at k ⊢;omega
    · intro w;rw [total_cons,l,e]
      simp only [lows,total_cons];omega
    intro D x
    rcases List.mem_cons.mp x with rfl|x
    · exact ⟨a,List.mem_cons_self,z,e⟩
    obtain ⟨y,r,i,s⟩ := m D x
    exact ⟨y,List.mem_cons_of_mem _ r,i,s⟩

end Ternary.Babbler
