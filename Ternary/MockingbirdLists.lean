import Ternary.MockingbirdPoints

/-! When one hole is shared the two parallel line lists cannot overlap. -/
namespace Ternary.Mockingbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


def parallelLow (s t j : I) (x : Box 6) :=
  if front s t j x = bit x s ∧ back s t j x=1 then 1 else 0

theorem distinct_three (h : Double L) (d : Slot L true s t j u)
    (g : Slot L true s t j l) (f : Slot L true t j s v)
    (k : weak L s t j u v w=1) (o : u≠l)
    {x : Box 6} (p : x∈L) (q : back s t j x=1)
    (i : ht x s u=1) (r : ht x s l=1) : False := by
  obtain ⟨v',a⟩ := side_witness x t
  obtain ⟨w',b⟩ := side_witness x j
  have n : live s t j x≠0 := by simp [live,rk,Kestrel.mark,q]
  have y := pin_live h d p n i a b
  have z := pin_live h g p n r a b
  have x' := (unique_hole h d k y).1
  subst v'
  rw [weak_rot L s t j] at k z
  exact o (unique_hole h f k z).2

theorem pay_six (h : Double L) (d : Band L s t j α)
    (f : Slot L true t j s v) (n : u≠α) (k : weak L s t j u v w=1) :
    6≤total L (parallelLow s t j) := by
  obtain ⟨l,y,o⟩ := third_letter u α
  have a := d u n; have b := d l o.symm
  have z : cutFee L s u (rk s t j 1)+cutFee L s l (rk s t j 1) ≤
      total L (parallelLow s t j) := by
    unfold cutFee
    rw [← total_plus]
    apply total_le
    intro x p
    change ht x s u * rk s t j 1 x + ht x s l * rk s t j 1 x ≤ _
    by_cases q : back s t j x=1
    · have r : ¬(ht x s u=1 ∧ ht x s l=1) :=
        fun ⟨i,j⟩ => distinct_three h a b f k y p q i j
      have i (g : ht x s u=1) := (J_shape a p g).2 (.inl q)
      have j' (g : ht x s l=1) := (J_shape b p g).2 (.inl q)
      rcases hit_cases x s u with x₁|x₁ <;> rcases hit_cases x s l with x₂|x₂ <;>
        simp [parallelLow,x₁,x₂,rk,Kestrel.mark,q,front] at r i j' ⊢ <;> grind
    simp [rk,Kestrel.mark,q]
  rw [(J_numbers a).1,(J_numbers b).1] at z
  exact z

end Ternary.Mockingbird
