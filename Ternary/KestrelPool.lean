import Ternary.KestrelStock

/-! Count small boxes twice only when a single front pair really joins two cells. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

theorem layer_low (h : Block L o true s t j) {k : Nat} (e : 0<k) :
    layer o s t j k (cells L s t j (low s t j)) = 7*spots L o s t j k ∧
    layer o s t j k (cells L s t j (lvol s t j)) = 22*spots L o s t j k := by
  unfold spots; rw [← layer_mul,← layer_mul]
  constructor
  · apply layer_eq; intro u v w r
    exact (J_cell h (u:=u) (v:=v) (w:=w) (r.symm ▸ e)).2.1
  apply layer_eq; intro u v w r
  obtain ⟨n,_,m,p,_⟩ := J_cell h (u:=u) (v:=v) (w:=w) (r.symm ▸ e)
  have := (stock_cell h u v w).2
  unfold cells; omega

theorem pool_low (h : Block L o true s t j) :
    total L (low s t j) + total L (branch s t j) =
      units L o s t j + 7*num L o s t j ∧
    total L (fun x => 2^front s t j x * lvol s t j x) =
      funds L o s t j + 22*num L o s t j := by
  have a := layer_low h (show 0<1 by decide)
  have b := layer_low h (show 0<2 by decide)
  have c := layer_low h (show 0<3 by decide)
  have r := layer_sum o s t j (cells L s t j (low s t j))
  have p := layer_sum o s t j (cells L s t j (lvol s t j))
  rw [a.1,b.1,c.1] at r
  rw [a.2,b.2,c.2] at p
  have x : total L (low s t j) + total L (branch s t j) =
      cube (cells L s t j (low s t j)) := by
    unfold cells; rw [cube_cell,← total_plus]
    apply Sora.same; intro y hy
    by_cases k : low s t j y = 0
    · simp [branch,k]
    have l := (low_mark h hy k).2.1
    rcases (show front s t j y=0 ∨ front s t j y=1 by omega) with e|e <;>
      simp [branch,mark,e] <;> omega
  rw [x,r,← cube_cell]
  unfold num funds units atZero
  unfold cells at p ⊢
  unfold mid at p
  rw [p]; simp only [mid,Nat.mul_add,Nat.add_assoc,and_self]

theorem weak_of_low (h : Block L o true s t j) {x : Box 6} (p : x∈L)
    (l : low s t j x=1) (e : 0 < deg o s t j u v w)
    (d : ht x s u=1) (r : ht x t v=1) (z : ht x j w=1) :
    weak L s t j u v w=1 ∧ cell L s t j u v w (core s t j)=0 := by
  have f := term_cell p d r z (low s t j)
  have g := J_cell h e
  omega

theorem layer_ge (o : I → Letter) (s t j : I) (u v w : Letter) (k : Nat)
    (r : deg o s t j u v w=k) (f : Net) : f u v w ≤ layer o s t j k f := by
  let g := fun i l d => mark (deg o s t j i l d) k * f i l d
  have n : g u v w ≤ cube g :=
    Nat.le_trans (Sora.sum3ge (g u v) w)
      (Nat.le_trans (Sora.sum3ge (fun d => sum3 (g u d)) v)
        (Sora.sum3ge (fun i => surface (g i)) u))
  change f u v w ≤ cube g
  have m : g u v w=f u v w := by simp [g,mark,r]
  exact Nat.le_trans (Nat.le_of_eq m.symm) n

end Ternary.Kestrel
