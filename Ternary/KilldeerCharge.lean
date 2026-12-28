import Ternary.KilldeerReserve

/-! Three disjoint lists of low entries would need thirty-three singleton sides. -/
namespace Ternary.Killdeer
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


theorem live_case {x : Box 6} (q : live s t j x≠0) :
    (back s t j x=1 ∨ back s t j x=2) ∧ live s t j x=1 := by
  unfold live rk Kestrel.mark at q ⊢
  by_cases a : back s t j x=1 <;> by_cases b : back s t j x=2 <;>
    simp [a,b] at q ⊢ <;> omega

def Apart (L : List (Box 6)) (s t j : I) (u r v : Letter) :=
  ∀ x∈L, live s t j x≠0 → ht x s u+ht x s r+ht x t v≤1

theorem one_charge (d : Slot L true s t j u) (e : Slot L true s t j r)
    (f : Slot L true t j s v) (n : u≠r) (k : Apart L s t j u r v)
    {x : Box 6} (p : x∈L) :
    2*(ht x s u * live s t j x + ht x s r * live s t j x + ht x t v * live s t j x)+
      ht x s u * top s t j x + ht x s r * top s t j x + ht x t v * knot t j s x ≤
      2 * free j x := by
  have a := hit_cases x s u
  have b := hit_cases x s r
  have c := hit_cases x t v
  rw [← Nat.add_mul,← Nat.add_mul]
  by_cases q : live s t j x=0
  · have y := (split_hits x s n).1
    rw [q,Nat.mul_zero,Nat.mul_zero,Nat.zero_add]
    unfold top knot rk free
    rw [← back_rot s t j]
    rcases flag_alt x s with i|i <;> rcases flag_alt x j with z|z <;>
      by_cases m : back s t j x=3 <;> simp [Kestrel.mark,m,i,z] <;> omega
  obtain ⟨w,l⟩ := live_case q
  have y : back s t j x≠3 := by omega
  have m := k x p q
  unfold top knot rk free
  rw [← back_rot s t j]
  simp only [Kestrel.mark,y,ite_false,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,l,Nat.mul_one]
  have i : ht x s u=1 → bit x j=0 := fun g => ((J_shape d p g).2 w).2
  have o : ht x s r=1 → bit x j=0 := fun g => ((J_shape e p g).2 w).2
  have z : ht x t v=1 → bit x j=0 := by
    intro g
    rw [back_rot s t j] at w
    exact ((J_shape f p g).2 w).1
  omega

theorem no_apart (h : Double L) (m : L.length=78) (d : Slot L true s t j u)
    (e : Slot L true s t j r) (f : Slot L true t j s v) (n : u≠r) :
    ¬ Apart L s t j u r v := by
  intro k
  have y : 2*(cutFee L s u (live s t j)+cutFee L s r (live s t j)+
        cutFee L t v (live s t j))+
      cutFee L s u (top s t j)+cutFee L s r (top s t j)+
      cutFee L t v (knot t j s) ≤ 2*total L (free j) := by
    simp only [cutFee,← total_scale,← total_plus]
    exact total_le _ _ _ (fun _ p => one_charge d e f n k p)
  rw [(J_numbers d).2.2.1,(J_numbers e).2.2.1,live_rot s t j,(J_numbers f).2.2.1,
    (costs d).1,(costs e).1,(costs f).2] at y
  have := (free_cap h m j).2
  omega

end Ternary.Killdeer
