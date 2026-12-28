import Ternary.RosellaProbe

/-! Counting the probes of one or two sides. -/
namespace Ternary.Rosella
open Lower Chart
set_option maxHeartbeats 2750000
set_option maxRecDepth 4096

open Greylag
open scoped Classical
variable {I : Type} {B : (I → Side) → Prop} {i j k l : I}
  {X : List (I × Cut)} {u v : Cut}

theorem exposure {b : I → Side} (h : B b) (i : I) (u : Cut) :
    shows u (b i) ≤ scan B i u := by
  have hb : ∀ s, shows u s≤1 := by
    intro s;unfold shows;omega
  have ht := hb (b i)
  by_cases e : shows u (b i)=1
  · have hh : scan B i u=1 := yes ⟨b,h,e⟩
    omega
  omega

theorem edge_card (s : Side) : Greylag.four (fun u => shows u s)=2 := by
  cases s <;> rename_i i <;> revert i <;> decide

theorem union_card (s t : Side) (h : s≠t) :
    3≤Greylag.four (fun u => max (shows u s) (shows u t)) := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide

theorem two (h : Live B) (i : I) : 2≤span B i := by
  obtain ⟨b,hb⟩ := h
  rw [←edge_card (b i)]
  exact Greylag.four_mono (exposure hb i)

theorem spread (h : Varies B i) : 3≤span B i := by
  obtain ⟨b,hb,c,hc,hne⟩ := h
  exact Nat.le_trans (union_card _ _ hne)
    (Greylag.four_mono (fun u => Nat.max_le.mpr ⟨exposure hb i u,exposure hc i u⟩))

theorem common {b c : I → Side} (hb : B b) (hc : B c) (ht : span B i<4) :
    ∃ u, shows u (b i)=1 ∧ shows u (c i)=1 := by
  apply Classical.byContradiction;intro no
  have h : Greylag.four (fun u => shows u (b i)+shows u (c i))≤span B i := by
    apply Greylag.four_mono
    intro u
    have h1 := exposure hb i u
    have h2 := exposure hc i u
    have h3 : scan B i u≤1 := le_one _
    by_cases s : shows u (b i)=1
    · have : shows u (c i)≠1 := fun e => no ⟨u,s,e⟩
      omega
    omega
  rw [Greylag.four_add,edge_card,edge_card] at h
  omega

end Ternary.Rosella
