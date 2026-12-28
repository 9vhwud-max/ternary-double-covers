import Ternary.PuffinForced

/-! Every additional rear-full square meets the transverse minimum. -/
namespace Ternary.Puffin
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}


variable {k o y δ ε : Letter}

/-- At a forced collision, every fully paired rear contribution
is from a parent of exactly the prescribed colour. -/
theorem pure (e : Six s t j a b c)
    (p : cell L s t j α k u (ink a b l r)=2)
    (z : Kestrel.count L s t j 3 α k u=2)
    {x : Box 6} (g : x∈L) (sx : ht x s α=1) (tx : ht x t k=1)
    (jx : ht x j u=1) (bx : back s t j x=3) : ink a b l r x=1 := by
  have n := Sora.flawless (by
    intro o _
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    by_cases n : ink a b l r o=0
    · simp [n]
    obtain ⟨i,j',_⟩ := ink_data n
    simp [i,rk,Kestrel.mark,(full_axes e j').2.2.2]) (p.trans z.symm) g
  simpa [sx,tx,jx,rk,Kestrel.mark,bx] using n

/-- The two possible transverse omissions for any additional square. -/
theorem other_tiles (e : Six s t j a b c)
    (n : Frame L s t j a b α v k o δ ε y l r w z)
    {x : Box 6} (g : x∈L) (sx : ht x s α=1)
    (bt : bit x t=1) (bj : bit x j=1) (bx : back s t j x=3)
    (i : ink a b l r x=0) (i' : ink a b w z x=0) :
    (notch x t=o ∧ notch x j=δ) ∨ (notch x t=k ∧ notch x j=ε) := by
  have t₁ (p : ht x t k=1) : ht x j δ=0 := by
    rcases hit_cases x j δ with q|q
    · exact q
    have := pure e n.left n.countL g sx p q bx
    omega
  have t₂ (p : ht x t o=1) : ht x j ε=0 := by
    rcases hit_cases x j ε with q|q
    · exact q
    have := pure e n.right n.countR g sx p q bx
    omega
  have y₀ := missing_one bj n.de
  rcases (split_hits x t n.ko).2 bt with p|p
  · have := t₁ p
    have : ht x t o=0 := by have := hit_cases x t o; have := t₂; omega
    exact .inl ⟨unique_notch bt this,unique_notch bj (t₁ p)⟩
  have := t₂ p
  have : ht x t k=0 := by have := hit_cases x t k; have := t₁; omega
  exact .inr ⟨unique_notch bt this,unique_notch bj (t₂ p)⟩

end Ternary.Puffin
