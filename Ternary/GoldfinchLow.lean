import Ternary.GoldfinchBills

/-! Count both transverse lists exactly once. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


/-- A low occurrence meeting one of the parallel minima misses
both of the transverse marks. -/
theorem low_misses (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) (q : live s t j x≠0)
    (n : u≠α) (y : ht x s u=1) : ht x t v=0 ∧ ht x j w=0 := by
  obtain ⟨r,o,i⟩ := third_letter u α
  obtain ⟨l,z,k,t',a',_⟩ := alignment h m d f g n i.symm o e
  obtain ⟨l',b'⟩ := side_witness x t
  obtain ⟨z',c'⟩ := side_witness x j
  constructor
  · rcases hit_cases x t v with r|r
    · exact r
    exact False.elim (k (unique_hole h (d u n) (pin_live h (d u n) p q y r c') a').1)
  rcases hit_cases x j w with r|r
  · exact r
  exact False.elim (t' (unique_hole h (d u n) (pin_live h (d u n) p q y b' r) a').2)

theorem low_selected (f : Slot L true t j s v)
    (g : Slot L true j s t w) {x : Box 6} (p : x∈L)
    (a : back s t j x=1 ∨ back s t j x=2)
    (i : 0<ht x t v+ht x j w) : bit x s=0 ∧ front s t j x≤1 := by
  rw [back_rot s t j] at a
  rcases hit_cases x t v with q|q
  · rw [back_rot t j s] at a
    have n : ht x j w=1 := by have := hit_cases x j w; omega
    have := (J_shape g p n).2 a
    have := bits x j
    unfold front; omega
  have := (J_shape f p q).2 a
  have := bits x t
  unfold front; omega

theorem low_mark (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c)
    {x : Box 6} (p : x∈L) {k : Nat} (i : k=1 ∨ k=2) :
    ht x t v*rk s t j k x + ht x j w*rk s t j k x≤B s t j k x := by
  by_cases z : back s t j x=k
  · have b : back s t j x=1 ∨ back s t j x=2 := by omega
    have q : live s t j x≠0 := by
      rcases b with r|r <;> simp [live,rk,Kestrel.mark,r]
    have := separate h m d f g e x p q
    by_cases y : 0<ht x t v+ht x j w
    · obtain ⟨w₁,w₂⟩ := low_selected f g p b y
      simpa [rk,Kestrel.mark,z,B,lowFee,w₁,w₂] using this
    simp only [rk,Kestrel.mark,z,ite_true,Nat.mul_one]; omega
  simp [rk,Kestrel.mark,z]

theorem marked_totals (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c) :
    6≤total L (B s t j 1) ∧ 8≤total L (B s t j 2) := by
  have y (k : Nat) (n : k=1 ∨ k=2) :
      cutFee L t v (rk t j s k)+cutFee L j w (rk j s t k)≤total L (B s t j k) := by
    unfold cutFee rk
    rw [← back_rot t j s,← back_rot s t j,← total_plus]
    exact total_le _ _ _ (fun _ p => low_mark h m d f g e p n)
  have q := y 1 (.inl rfl)
  have r := y 2 (.inr rfl)
  rw [(J_numbers f).1,(J_numbers g).1] at q
  rw [(J_numbers f).2.1,(J_numbers g).2.1] at r
  exact ⟨q,r⟩

end Ternary.Goldfinch
