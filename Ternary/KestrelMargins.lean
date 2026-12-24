import Ternary.KestrelCorrect

/-! Every rear letter receives two core points on an unpinned cell, zero on a pin. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def edge01 (s t j : I) : Weight := fun x => rk s t j 0 x + rk s t j 1 x
def edge23 (s t j : I) : Weight := fun x => rk s t j 2 x + rk s t j 3 x

theorem correct_cut (z : Six s t j a b c) (r : Correct L s t j u v w a)
    {x : Box 6} (p : x ∈ L) (i : ht x s u=1) (l : ht x t v=1) (m : ht x j w=1) :
    2^(back s t j x-bit x a)=edge01 s t j x+4*edge23 s t j x ∧
    (1+bit x a)*edge01 s t j x=rk s t j 0 x+2*rk s t j 1 x := by
  obtain ⟨x0,x3⟩ := mark_axis z x
  obtain ⟨x1,x2⟩ := r x p i l m
  have := back_cap z x
  rcases (show back s t j x=0 ∨ back s t j x=1 ∨ back s t j x=2 ∨ back s t j x=3 by omega)
    with e|e|e|e
  · simp [edge01,edge23,rk,mark,e,x0 e]
  · simp [edge01,edge23,rk,mark,e,x1 e]
  · simp [edge01,edge23,rk,mark,e,x2 e]
  · simp [edge01,edge23,rk,mark,e,x3 e]

theorem slice_two (h : Block L o true s t j) (y : 0 < deg o s t j u v w)
    (z : Six s t j a b c) (r : Correct L s t j u v w a) (i : Letter) :
    slotSum L s t j u v w a i (edge01 s t j)=2 := by
  have g (k : Letter) :
      slotSum L s t j u v w a k (edge01 s t j)+4*slotSum L s t j u v w a k (edge23 s t j)=18 := by
    obtain ⟨st,sj,sa,_,_,tj,ta,_,_,ja,_⟩ := (show Six s t j a b c from z)
    rw [← view4 h.cov st sj tj sa ta ja u v w k]
    unfold slotSum
    rw [← cell_scale,← cell_add]
    apply cell_eq; intro x p i l m
    have d := (correct_cut z r p i l m).1
    simp only [d,Nat.mul_add,Nat.mul_left_comm]
  have eq : sum3 (fun k => slotSum L s t j u v w a k (edge01 s t j)) = 6 := by
    rw [slices]
    have p : count L s t j 0 u v w + 2*count L s t j 1 u v w = 6 := by
      obtain ⟨_,_,k,_,l⟩ := J_cell h y; omega
    unfold count at p
    rw [← cell_scale,← cell_add] at p
    refine Eq.trans (cell_eq ?_) p
    exact fun _ d m n e => (correct_cut z r d m n e).2
  have l (k : Letter) : 2 ≤ slotSum L s t j u v w a k (edge01 s t j) := by
    have := g k; omega
  exact (sum_eq_cap l (Eq.trans (show sum3 (fun _ => 2)=6 from rfl) eq.symm) i).symm

theorem slice_core (h : Block L o true s t j) (y : 0 < deg o s t j u v w)
    (z : Six s t j a b c) (i : Letter) :
    slotSum L s t j u v w a i (core s t j)+2*weak L s t j u v w=2 := by
  obtain ⟨a0,_,m,n,r⟩ := J_cell h y
  by_cases e : weak L s t j u v w=0
  · rw [e] at m n ⊢
    have f : Correct L s t j u v w a := by
      intro x p i l k
      have b1 := missing_rank (show count L s t j 1 u v w=0 by omega) p i l k
      have b2 := missing_rank (show count L s t j 2 u v w=0 by omega) p i l k
      exact ⟨fun q => False.elim (b1 q),fun q => False.elim (b2 q)⟩
    have k : cell L s t j u v w (core s t j) = cell L s t j u v w (edge01 s t j) := by
      unfold edge01; rw [cell_add,a0]
      unfold count at *; omega
    have eq : slotSum L s t j u v w a i (core s t j) = slotSum L s t j u v w a i (edge01 s t j) := by
      unfold slotSum
      apply cell_eq; intro x p a b c
      have eq := Sora.flawless (by
        intro b _
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_left
        unfold core edge01 heavy mark; split <;> simp) k p
      simp only [a,b,c,Nat.one_mul] at eq
      rw [eq]
    rw [eq,slice_two h y z f]
  have := slice_le (f:=core s t j) L s t j u v w a i
  omega

end Ternary.Kestrel
