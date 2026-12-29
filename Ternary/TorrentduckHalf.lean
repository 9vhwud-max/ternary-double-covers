import Ternary.TorrentduckPackets

/-! An integral dimension obstruction for a union of pinned packets. -/
namespace Ternary.Torrentduck
open Lower Chart
set_option maxHeartbeats 3730000
set_option maxRecDepth 4096

open scoped Classical
variable {α β : Type}
variable {V : List α} {W : List β}
variable {T : (α → Int) → α → Int} {G U : α → Prop} {K : List α}

theorem split_count (G : α → Prop) (K : List α) :
    (K.filter fun x => decide (G x)).length+(K.filter fun x => decide (¬G x)).length=K.length := by
  induction K with
  | nil => rfl
  | cons x K ih => simp at ih; by_cases a : G x <;> simp [a] <;> omega

theorem half (h : MapZ T) (a : ∀ x, x∈V) (o : Orthogonal V T)
    (n : K.Nodup)
    (v : ∀ f, Sparse f G → ∀ y, y∉K → T f y=0)
    (s : ∀ x, G x → ∃ R : α → Prop, R x ∧ Packet T G R) :
    2*(K.filter fun x => decide (G x)).length≤K.length := by
  by_cases e : (K.filter fun x => decide (G x)).length≤(K.filter fun x => decide (¬G x)).length
  · have := split_count G K;omega
  obtain ⟨f,p,⟨x,b⟩,u⟩ := kernel h (List.filter_sublist.nodup n) (Nat.lt_of_not_ge e)
  have r : Sparse f G := by
    intro y z
    exact p y (by simp [z])
  have y : Sparse (T f) G := by
    intro z j
    by_cases k : z∈K
    · exact u z (by simp [k,j])
    exact v f r _ k
  have z : G x := Classical.byContradiction fun j => b (r x j)
  obtain ⟨R,l,t⟩ := s x z
  have i := confine h a o t r y x
  exact False.elim (b (by simpa [mask,l] using i))

end Ternary.Torrentduck
