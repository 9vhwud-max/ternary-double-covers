import Ternary.TorrentduckLinear

/-! More permitted coordinates than tests give an integral kernel vector. -/
namespace Ternary.Torrentduck
open Lower Chart
set_option maxHeartbeats 3730000
set_option maxRecDepth 4096

open scoped Classical
variable {α β : Type}
variable {V : List α} {W : List β}
variable {T : (α → Int) → β → Int}

theorem away {p f : α → Int} {w : β} {i : α}
    (u : T p w≠0) (v : p i≠0) (a : f i=0) (b : ∃ x, f x≠0) :
    ∃ x, T p w*f x-T f w*p x≠0 := by
  by_cases z : T f w=0
  · obtain ⟨x,t⟩ := b
    exact ⟨x,by rw [z,Int.zero_mul,Int.sub_zero];exact Int.mul_ne_zero u t⟩
  refine ⟨i,?_⟩
  rw [a,Int.mul_zero,Int.zero_sub]
  exact Int.neg_ne_zero.mpr (Int.mul_ne_zero z v)

theorem kernel (h : MapZ T) (n : V.Nodup) (y : W.length<V.length) :
    ∃ f : α → Int, Lives f V ∧ (∃ x, f x≠0) ∧ ZeroOn (T f) W := by
  induction W generalizing V T with
  | nil =>
    obtain ⟨f,u,v⟩ := seed y
    exact ⟨f,u,v,by simp [ZeroOn]⟩
  | cons w W ih =>
    rw [List.length_cons] at y
    by_cases r : ∃ p : α → Int, Lives p V ∧ T p w≠0 ∧ ∃ i, p i≠0
    · obtain ⟨p,s,u,i,v⟩ := r
      have a : i∈V := Classical.byContradiction fun z => v (s i z)
      obtain ⟨f,b,c,e⟩ := ih (linear h p w) (V:=V.erase i) (n.erase i)
        (by rw [List.length_erase_of_mem a];omega)
      refine ⟨fun x => T p w*f x-T f w*p x,?_,away u v (b i (n.not_mem_erase)) c,?_⟩
      · intro x z
        dsimp only
        rw [s _ z,b _ (fun q => z (List.mem_of_mem_erase q))]
        simp
      intro k l
      rw [combine h]
      rcases List.mem_cons.mp l with rfl|t
      · simp [eliminate,Int.mul_comm]
      exact e _ t
    obtain ⟨f,b,c,e⟩ := ih h n (by omega)
    refine ⟨f,b,c,?_⟩
    intro k l
    rcases List.mem_cons.mp l with rfl|t
    · exact Classical.byContradiction fun q => r ⟨f,b,q,c⟩
    exact e _ t

end Ternary.Torrentduck
