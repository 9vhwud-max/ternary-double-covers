import Ternary.WagtailColumn

/-! Two active projections in an ordinary column require four distinct occurrences. -/
namespace Ternary.Wagtail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

theorem dots_cap (L : List (Box d)) (D : Distinct i j k) (v u w : Z) :
    dots L i j k v u w ≤ row L i k j v w + points L i k v w := by
  unfold dots row points
  rw [← total_plus]; apply total_le; intro x _
  rw [ite_eq_right (show ¬(j=i ∨ j=k) from fun e => e.elim D.1.symm D.2.2)]
  have := wide_bit x j; have := hit_bit x j u
  grind

theorem dots_floor (L : List (Box d)) (D : Distinct i j k) (v u w : Z) :
    face L (packet i j k) i k v w + face L (packet i j k) j k u w ≤
      loadAt L i j k w + dots L i j k v u w := by
  unfold face loadAt freqAt dots
  rw [← total_plus,← total_plus]
  apply total_le; intro x _
  by_cases z : packet i j k x = 0
  · simp [z]
  have h : packet i j k x = 1 ∧ pairs x = wide x i + wide x j + wide x k := by
    have := wide3 x D.1 D.2.1 D.2.2
    unfold packet pair cube at *
    grind
  rw [h.1,ite_eq_left h.2]
  have := hit_bit x i v; have := hit_bit x j u; have := hit_bit x k w
  grind

theorem Strip.paid (P : Strip L i j k) (H : Hub L s o)
    (r : j=s → w ≠ o k) (t : i=s → w ≠ o k)
    (a : 0 < col L s o i j k w) (c : 0 < col L s o j i k w) :
    4 ≤ loadAt L i j k w := by
  obtain ⟨v,hv⟩ := lit_witness a
  obtain ⟨u,hu⟩ := lit_witness c
  have v0 : ¬blocked s o i k v w := by intro e; simp [lit,e] at hv
  have z := safe H P.dist.2.1 P.left v0
  have e := dots_even H.double P.dist.1 P.dist.2.1 P.dist.2.2 v u w
  have y := dots_cap L P.dist v u w
  have x := dots_floor L P.dist v u w
  rw [← P.only H v w r,packet_swap i j,← P.rev.only H u w t] at x
  have a1 := lit_cost H P.dist P.left v w
  have b1 := lit_cost H P.rev.dist P.right u w
  have aa : row L i k j v w ≤ loadAt L i j k w := by
    rw [P.only H v w r,face_flip]
    apply total_le; intro x _; exact mul_le_hit x i v _
  omega

end Ternary.Wagtail
