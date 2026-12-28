import Ternary.NighthawkClean

/-! Split an indexed family using high representatives whenever possible. -/
namespace Ternary.Nighthawk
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

variable {u : α → Signal 3}

theorem partition (h : Good S u) :
    ∃ H W : List (List (Box 3)), Legal H ∧ (∀ C∈W, Panel C) ∧
      Railbird.base S u=Railbird.base H bit+Railbird.base W firstBit ∧
      (∀ w, total S (fun a => u a w)=highs H w+lows W w) ∧
      (∀ w, total S (fun a => pressure (u a) w)=lows W w) := by
  induction S with
  | nil => exact ⟨[],[],by simp [Legal],by simp,rfl,fun _ => rfl,fun _ => rfl⟩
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
      intro w
      rw [total_cons,low_only (show Strong (u a) from ⟨C,b,c,e⟩),Nat.zero_add,m]
    obtain ⟨C,b,e⟩ := (h a List.mem_cons_self).resolve_left z
    refine ⟨H,C::W,p,?_,?_,?_,?_⟩
    · intro D n;rcases List.mem_cons.mp n with rfl|n
      · exact b
      exact q _ n
    · simp only [Railbird.base,total_cons,e] at k ⊢;omega
    · intro w;rw [total_cons,l,e]
      simp only [lows,total_cons];omega
    intro w
    rw [total_cons,m,pressure,ite_eq_right z,e]
    rfl

end Ternary.Nighthawk
