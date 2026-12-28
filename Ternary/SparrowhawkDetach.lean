import Ternary.SparrowhawkVeil

/-! A maximal singleton pattern with only one labelling splits off evenly. -/
namespace Ternary.Sparrowhawk
open Lower Chart
set_option maxHeartbeats 2670000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

noncomputable def like (b c : Box d) : Bool := decide (label b=label c)

theorem restriction (b : Box d) (w : Window d)
    (hh : ∀ c∈L, pairs b≤pairs c)
    (hu : ∀ c∈L, Aligned (label b) (label c) → label b=label c) :
    total (L.filter (like b)) (vol w)%2 =
      (factor b w * total L (vol (veil b w)))%2 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have he := ih (fun _ hc => hh _ (List.mem_cons_of_mem _ hc))
      (fun _ hc => hu _ (List.mem_cons_of_mem _ hc))
    have hs := hh c List.mem_cons_self
    have hv := hu c List.mem_cons_self
    rw [List.filter_cons,total_cons,Nat.mul_add]
    by_cases hz : label b=label c
    · have := match_total hz w
      have ha : like b c=true := by simp [like,hz]
      rw [ite_eq_left ha,total_cons,this]
      omega
    have hz' : vol (veil b w) c%2=0 := by
      exact Classical.byContradiction (fun hn => hz (hv ((forces b c w hn).2 hs)))
    have hf : like b c≠true := by simp [like,hz]
    rw [ite_eq_right hf,he,Nat.add_mod,Nat.mul_mod (factor b w) (vol (veil b w) c),hz']
    simp

theorem sums_perm {α : Type} {U W : List α} (h : U.Perm W) (f : α → Nat) :
    total U f=total W f := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [total_cons,total_cons,ih]
  | swap a b T => simp only [total_cons];omega
  | trans _ _ ih it => exact ih.trans it

theorem detach (h : Even L) (hu : Unique L) (hb : b∈L) (hh : ∀ c∈L, pairs b≤pairs c) :
    Even (L.filter (like b)) ∧ Even (L.filter (fun c => !(like b c))) := by
  have left : Even (L.filter (like b)) := by
    intro w
    rw [restriction b w hh (hu _ hb),Nat.mul_mod,h]
    simp
  refine ⟨left,?_⟩
  intro w
  have hs : total (L.filter (like b)) (vol w)+total (L.filter (fun c => !(like b c)))
      (vol w)=total L (vol w) := by
    have hp := List.filter_append_perm (like b) L
    simpa [total] using sums_perm hp (vol w)
  have := left w
  have := h w
  omega

end Ternary.Sparrowhawk
