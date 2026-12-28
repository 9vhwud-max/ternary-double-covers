import Ternary.GoldfinchLow

/-! All sixteen rear-rank-two entries, with reuse only across the parallel pair. -/
namespace Ternary.Goldfinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem four_pay (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c)
    (n : u≠α) (y : r≠α) (o : u≠r) {x : Box 6} (p : x∈L) :
    ht x t v*rk s t j 2 x+ht x j w*rk s t j 2 x+
      ht x s u*rk s t j 2 x+ht x s r*rk s t j 2 x ≤ D s t j x := by
  by_cases z : back s t j x=2
  · have l : live s t j x≠0 := by simp [live,rk,Kestrel.mark,z]
    have k := low_mark h m d f g e p (k:=2) (.inr rfl)
    have j₀ : rk s t j 2 x=1 := by simp [rk,Kestrel.mark,z]
    have b := (split_hits x s o).1
    have a : ht x s u+ht x s r=0 ∨
        (ht x t v+ht x j w=0 ∧ front s t j x=bit x s) := by
      rcases hit_cases x s u with i|i
      · rcases hit_cases x s r with z'|z'
        · left; omega
        have := low_misses h m d f g e p l y z'
        have := (J_shape (d r y) p z').2 (.inr z)
        right; unfold front; omega
      have := low_misses h m d f g e p l n i
      have := (J_shape (d u n) p i).2 (.inr z)
      right; unfold front; omega
    have := bits x s
    unfold B lowFee at k
    unfold D jointFee lowFee
    simp only [j₀,Nat.mul_one] at k ⊢
    split at k <;> split <;> split <;> omega
  simp [rk,Kestrel.mark,z]

theorem four_cost (h : Double L) (m : L.length=78)
    (d : Band L s t j α) (f : Slot L true t j s v)
    (g : Slot L true j s t w) (e : Six s t j a b c) :
    16≤total L (D s t j) := by
  obtain ⟨u,r,n,y,o⟩ := Sora.other α
  have k : cutFee L t v (rk t j s 2)+cutFee L j w (rk j s t 2)+
      cutFee L s u (rk s t j 2)+cutFee L s r (rk s t j 2)≤total L (D s t j) := by
    unfold cutFee rk
    rw [← back_rot t j s,← back_rot s t j,← total_plus,← total_plus,← total_plus]
    exact total_le _ _ _ (fun _ p => four_pay h m d f g e n y o p)
  rw [(J_numbers f).2.1,(J_numbers g).2.1,(J_numbers (d u n)).2.1,
    (J_numbers (d r y)).2.1] at k
  exact k

end Ternary.Goldfinch
