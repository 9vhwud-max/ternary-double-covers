import Ternary.TurnicidStrict

/-! Separate all labels, or find an unbalanced one with a parallel rival. -/
namespace Ternary.Petronia
open Lower Chart
set_option maxHeartbeats 2710000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat Pomarine Turnicid
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

/-- A decomposition into separate even one-label lists. -/
def Sorted (L : List (Box d)) :=
  ∃ A : List (List (Box d)), L.Perm A.flatten ∧ Solid A ∧ ∀ C∈A, OneLabel C

/-- A pair of parallel labels, one of which fails evenness in an
even subfamily. Only membership of the subfamily is needed. -/
def Fault (L : List (Box d)) :=
  ∃ D : List (Box d), D ⊆ L ∧ Even D ∧ ∃ b∈D, ∃ c∈D,
    Aligned (label b) (label c) ∧ label b≠label c ∧ ¬Even (D.filter (like b))

theorem classify (h : Even L) : Sorted L ∨ Fault L := by
  suffices q : ∀ n, ∀ B : List (Box d), B.length=n → Even B → Sorted B ∨ Fault B from
    q _ L rfl h
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro B hlen he
    by_cases hz : B=[]
    · subst B; exact .inl ⟨[],.refl _,by simp [Solid],by simp⟩
    obtain ⟨b,hb,hm⟩ := smallest B hz
    let C := B.filter (like b)
    let D := B.filter (fun c => !(like b c))
    have hp : (C++D).Perm B := List.filter_append_perm (like b) B
    have hc : b∈C := by simp [C,like,hb]
    have hd : D ⊆ B := fun _ hg => (List.mem_filter.mp hg).1
    by_cases ec : Even C
    · have ed : Even D := by
        intro w
        have ht : total C (vol w)+total D (vol w)=total B (vol w) := by
          simpa [total] using sums_perm hp (vol w)
        have := ec w
        have := he w
        omega
      have hh : D.length<n := by
        have := hp.length_eq
        rw [List.length_append] at this
        have := List.length_pos_of_mem hc
        omega
      rcases ih _ hh D rfl ed with ⟨V,hv,ht,ho⟩|⟨E,hE,hr⟩
      · left
        refine ⟨C::V,?_,?_,?_⟩
        · rw [List.flatten_cons]
          exact hp.symm.trans (hv.append_left C)
        · intro E hE
          rcases List.mem_cons.mp hE with rfl|hE'
          · exact ec
          exact ht _ hE'
        intro E hE
        rcases List.mem_cons.mp hE with rfl|hE'
        · refine ⟨List.ne_nil_of_mem hc,label b,?_⟩
          intro a ha
          exact (of_decide_eq_true (show like b a=true from (List.mem_filter.mp ha).2)).symm
        exact ho _ hE'
      exact .inr ⟨E,fun _ hx => hd (hE hx),hr⟩
    right
    refine ⟨B,fun _ hh => hh,he,b,hb,?_⟩
    apply Classical.byContradiction
    intro no
    have unique : ∀ c∈B, Aligned (label b) (label c) → label b=label c :=
      fun c hc hh => Classical.byContradiction (fun ne => no ⟨c,hc,hh,ne,ec⟩)
    apply ec
    intro w
    rw [restriction b w hm unique,Nat.mul_mod,he]
    simp

end Ternary.Petronia
