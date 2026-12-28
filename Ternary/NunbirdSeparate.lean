import Ternary.NunbirdNarrow

/-! Set aside the high bits for which the two strict ledger tests apply. -/
namespace Ternary.Nunbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow
variable {s : Pattern d}

def Legal (V : List (List (Box 3))) := ∀ C∈V, Panel C ∧ Twice C

theorem broad_split (h : Legal V) :
    ∃ (H : List (List (Box 3))) (B : List (Box 3)),
      (∀ C∈H, Panel C ∧ Twice C ∧ Broad C) ∧
      (∀ C∈V, Broad C → C∈H) ∧
      Railbird.base H bit+B.length≤Railbird.base V bit ∧
      ∀ w, highs V w≤highs H w+total B (mark w) := by
  induction V with
  | nil => exact ⟨[],[],by simp,by simp,Nat.le_refl _,fun _ => Nat.le_refl _⟩
  | cons C V ih =>
    obtain ⟨H,B,r,m,n,s⟩ := ih (fun _ t => h _ (List.mem_cons_of_mem _ t))
    obtain ⟨a,p⟩ := h C List.mem_cons_self
    by_cases k : Broad C
    · refine ⟨C::H,B,?_,?_,?_,?_⟩
      · intro D u;rcases List.mem_cons.mp u with rfl|u
        · exact ⟨a,p,k⟩
        exact r _ u
      · intro D u q;rcases List.mem_cons.mp u with rfl|u
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (m D u q)
      · simp only [Railbird.base,total_cons] at n ⊢
        omega
      intro w
      have := s w
      simp only [highs,total_cons] at this ⊢
      omega
    obtain ⟨M,j,t⟩ := small_masks a p (by unfold Broad at k;omega)
    refine ⟨H,M++B,r,?_,?_,?_⟩
    · intro D u q;rcases List.mem_cons.mp u with rfl|u
      · contradiction
      exact m _ u q
    · simp only [Railbird.base,total_cons,List.length_append] at n ⊢
      omega
    intro w
    have u : total (M++B) (mark w)=total M (mark w)+total B (mark w) := by simp [total]
    rw [u]
    have y : highs (C::V) w=bit C w+highs V w := rfl
    rw [y]
    have := t w;have := s w;omega

end Ternary.Nunbird
