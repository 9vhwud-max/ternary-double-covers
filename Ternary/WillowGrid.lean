import Ternary.WillowPin

/-! Two fixed column sums turn the three by three array into a permutation. -/
namespace Ternary.Willow
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev cutFee (L : List (Box 6)) (s : I) (u : Letter) (w : Box 6 → Nat) :=
  total L (fun x => (axis x s).hit u * w x)

theorem cut_total (L : List (Box 6)) (s : I) (w : Box 6 → Nat) :
    cutFee L s 0 w + cutFee L s 1 w + cutFee L s 2 w =
      total L (fun x => (1+bit x s) * w x) := by
  simp only [cutFee,← total_plus]
  apply congrArg (total L); funext x
  rw [← Nat.add_mul,← Nat.add_mul,side_mass]; rfl

theorem cut_full {L : List (Box 6)} {s : I} {w : Box 6 → Nat} {n : Nat}
    (p : ∀ u, cutFee L s u w = n) :
    total L (fun x => (1+bit x s)*w x) = 3*n := by
  rw [← cut_total,p,p,p]; omega

def pins (L : List (Box 6)) (s t j : I) (u v : Letter) :=
  inspect L s u t v (pin j)

def columnSum (f : Letter → Letter → Nat) (v : Letter) := f 0 v + f 1 v + f 2 v

theorem grid {f : Letter → Letter → Nat} {v w : Letter} (ne : v ≠ w)
    (e : ∀ u a, f u a=0 ∨ f u a=7) (p : ∀ u, f u 0+f u 1+f u 2=7)
    (a : columnSum f v=7) (b : columnSum f w=7) (z : Letter) : ∃ u, f u z=7 := by
  have k : columnSum f 0 + columnSum f 1 + columnSum f 2=21 := by
    have := p 0; have := p 1; have := p 2
    unfold columnSum; omega
  have g : columnSum f z=7 := by
    rcases three_letters v with rfl|rfl|rfl <;> rcases three_letters w with rfl|rfl|rfl <;>
      try contradiction
    all_goals rcases three_letters z with rfl|rfl|rfl <;> omega
  unfold columnSum at g
  rcases e 0 z with e0|e0
  · rcases e 1 z with e1|e1
    · exact ⟨2,by omega⟩
    · exact ⟨1,e1⟩
  · exact ⟨0,e0⟩

variable {L : List (Box 6)} {s t j : I} {v w : Letter}

def livePin (s t j : I) (x : Box 6) := pin j x (pairs x-(bit x s+bit x t))

theorem pin_column (d : Place L t v s (.main j)) :
    columnSum (pins L s t j) v=7 := by
  unfold columnSum pins
  simp only [exchange L s _ t v]
  exact (pin_total d).sum

theorem pin_lower (h : Double L) (ne : v ≠ w)
    (p : ∀ u, Place L s u t (.main j))
    (x : Place L t v s (.main j)) (y : Place L t w s (.main j)) :
    21 ≤ total L (fun z => (1+bit z t) * livePin s t j z) := by
  have r (a : Letter) : 7 ≤ cutFee L t a (livePin s t j) := by
    have e (u b : Letter) : pins L s t j u b=0 ∨ pins L s t j u b=7 :=
      (pinned h (p u) b).imp And.right And.right
    obtain ⟨u,k⟩ := grid ne e (fun u => (pin_total (p u)).sum) (pin_column x) (pin_column y) a
    rw [← k]
    unfold pins inspect cutFee livePin
    apply total_le; intro z _
    have g : (axis z s).hit u ≤ 1 := by cases axis z s <;> simp [Side.hit] <;> split <;> omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ g) (Nat.le_of_eq (Nat.one_mul _))
  rw [← cut_total]
  have := r 0; have := r 1; have := r 2
  omega

end Ternary.Willow
