import Ternary.SparrowhawkDetach

/-! Even decomposition by canonical templates whenever the singleton sets determine the letters. -/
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

theorem smallest (L : List (Box d)) (hn : L≠[]) :
    ∃ b∈L, ∀ c∈L, pairs b≤pairs c := by
  induction L with
  | nil => cases hn rfl
  | cons b L ih =>
    by_cases hz : L=[]
    · subst L; exact ⟨b,List.mem_cons_self,by simp⟩
    obtain ⟨c,hc,hm⟩ := ih hz
    by_cases hh : pairs b≤pairs c
    · refine ⟨b,List.mem_cons_self,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha'
      · exact Nat.le_refl _
      exact Nat.le_trans hh (hm _ ha')
    refine ⟨c,List.mem_cons_of_mem _ hc,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha'
    · omega
    exact hm _ ha'

def OneLabel (C : List (Box d)) := C≠[] ∧ ∃ e, ∀ b∈C, label b=e

/-- No bound on the number of labels. -/
theorem peel (h : Even L) (hu : Unique L) :
    ∃ A : List (List (Box d)), L.Perm A.flatten ∧ Solid A ∧ ∀ C∈A, OneLabel C := by
  suffices q : ∀ n, ∀ B : List (Box d), B.length=n → Even B → Unique B →
      ∃ V : List (List (Box d)), B.Perm V.flatten ∧ Solid V ∧ ∀ C∈V, OneLabel C from
    q _ L rfl h hu
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hlen he hs
    by_cases hz : B=[]
    · subst B; exact ⟨[],.refl _,by simp [Solid],by simp⟩
    obtain ⟨b,hb,hm⟩ := smallest B hz
    let C := B.filter (like b)
    let D := B.filter (fun c => !(like b c))
    have hp : (C++D).Perm B := List.filter_append_perm (like b) B
    have hc : b∈C := by simp [C,like,hb]
    have hd : D ⊆ B := fun _ hg => (List.mem_filter.mp hg).1
    obtain ⟨ec,ed⟩ := detach he hs hb hm
    have hh : D.length<n := by
      have := hp.length_eq
      rw [List.length_append] at this
      have := List.length_pos_of_mem hc
      omega
    obtain ⟨V,hv,ht,ho⟩ := ih _ hh D rfl ed (fun a ha c hc => hs a (hd ha) c (hd hc))
    refine ⟨C::V,?_,?_,?_⟩
    · rw [List.flatten_cons]
      exact hp.symm.trans (hv.append_left C)
    · intro E hE
      rcases List.mem_cons.mp hE with hEq|hE'
      · subst E; exact ec
      exact ht _ hE'
    intro E hE
    rcases List.mem_cons.mp hE with hEq|hE'
    · subst E
      refine ⟨List.ne_nil_of_mem hc,label b,?_⟩
      intro a ha
      have hin : like b a=true := (List.mem_filter.mp ha).2
      exact (of_decide_eq_true hin).symm
    exact ho _ hE'

end Ternary.Sparrowhawk
