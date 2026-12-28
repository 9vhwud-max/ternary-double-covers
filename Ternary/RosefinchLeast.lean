import Ternary.RosefinchMeet

/-! Extract a coefficient at an ordinary box with the fewest singleton positions. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

theorem top {α : Type} {x : α} {S : List α} (f : α → Nat) (h : x∈S) : f x ≤ total S f := by
  induction S with
  | nil => cases h
  | cons y S ih =>
    rw [total_cons]
    rcases List.mem_cons.mp h with rfl|m
    · omega
    have := ih m;omega

theorem least (h : L≠[]) : ∃ b∈L, ∀ c∈L, height b≤height c := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    by_cases e : L=[]
    · exact ⟨x,List.mem_cons_self,by simp [e]⟩
    obtain ⟨b,hb,g⟩ := ih e
    by_cases u : height x≤height b
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro c m;rcases List.mem_cons.mp m with rfl|z
      · exact Nat.le_refl _
      exact Nat.le_trans u (g _ z)
    refine ⟨b,List.mem_cons_of_mem x hb,?_⟩
    intro c m;rcases List.mem_cons.mp m with rfl|z
    · omega
    exact g c z

theorem no_rise (h : Panel L) (p : Twice L)
    (k : 2^j*L.length≤CometCore.weight L) (a : ∀ c∈L, height b≤height c) :
    coeff b (bit L)≤0 := by
  by_cases e : L=[]
  · subst L; change coeff b (sheet [] high)≤0
    rw [(no_panel b high rfl).1];omega
  obtain ⟨c,m⟩ := List.exists_mem_of_ne_nil L e
  rcases cases_height (a _ m) with u|u
  · have := diagonal h (panel_align h m u) p
    omega
  have z : coeff b (bit L)=0 := absent h m u high rfl
  omega

theorem add_nonpos {α : Type} (S : List α) (f : α → Window j → Nat)
    (g : ∀ x∈S, coeff b (f x)≤0) :
    coeff b (fun w => total S (fun x => f x w))≤0 := by
  induction S with
  | nil => change coeff b (fun _ => 0)≤0;rw [coeff_zero];omega
  | cons x S ih =>
    have t := ih (fun y m => g y (List.mem_cons_of_mem _ m))
    have := g x List.mem_cons_self
    simp only [total_cons,coeff_add]
    omega

end Ternary.Rosefinch
