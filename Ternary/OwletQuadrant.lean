import Ternary.OwletWeight

/-! At a bid of two the colour correlation is exact. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

/-- A local inequality for two signs and a nonnegative weight.
The four choices of p,q give all four quadrants. -/
theorem quadrant (x y t p q : Int) (a : x = -1 ∨ x = 0 ∨ x = 1)
    (b : y = -1 ∨ y = 0 ∨ y = 1) (u : 0 ≤ t)
    (c : p = -1 ∨ p = 1) (e : q = -1 ∨ q = 1) :
    0 ≤ t + p*(x*t) + q*(y*t) + (p*q)*(x*y*t) := by
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
    rcases c with rfl|rfl <;> rcases e with rfl|rfl <;> omega

theorem odd_of_live (h : Punctured L r) (z : a ∈ L) (v : 0 < bid r m a) :
    pop m % 2 = 1 := by
  by_cases e : pop m % 2 = 0
  · have := even_empty h e z;omega
  omega

theorem quadrant_le (h : Punctured L r) (z : a ∈ L) (v : bid r m a = 2)
    (i j : Fin d) (p q : Int) (c : p = -1 ∨ p = 1) (e : q = -1 ∨ q = 1) :
    2 + p*(hue r i a*2) + q*(hue r j a*2) + (p*q)*(hue r i a*hue r j a*2) ≤
      4 + (p*q)*freq L r m (cross r i j) := by
  have k := odd_of_live h z (show 0 < bid r m a by omega)
  have t := zsum_member (B:=L) (f:=fun b => bid r m b + p*(hue r i b*bid r m b) +
      q*(hue r j b*bid r m b) + (p*q)*(hue r i b*hue r j b*bid r m b))
    (fun b l => quadrant _ _ _ _ _ (hue_set r i b) (hue_set r j b) (legal h m l).1 c e) z
  simp only [v,zsum_plus,z_scale,sum_four h,k,ite_eq_right (by decide : (1:Nat) ≠ 0)] at t
  have x := balance_one h m i
  have y := balance_one h m j
  unfold freq at x y
  rw [x,y,Int.mul_zero,Int.mul_zero,Int.add_zero,Int.add_zero] at t
  exact t

theorem fixed_pair (h : Punctured L r) (z : a ∈ L) (v : bid r m a = 2)
    (i j : Fin d) (e : hue r j a ≠ 0) :
    freq L r m (cross r i j) = 4 * (hue r i a * hue r j a) := by
  have x := hue_set r i a
  have y := hue_set r j a
  have c : hue r j a = -1 ∨ hue r j a = 1 := by omega
  have s := quadrant_le h z v i j 1 (hue r j a) (by decide) c
  have t := quadrant_le h z v i j (-1) (hue r j a) (by decide) c
  rcases c with c|c <;> rw [c] at s t ⊢ <;> omega

theorem z_pair {A : List α} {f : α → Int} {x y : α} (z : x ∈ A) (u : y ∈ A)
    (e : x ≠ y) (b : ∀ c ∈ A, 0 ≤ f c) : f x + f y ≤ zsum A f := by
  induction A with
  | nil => cases z
  | cons a A ih =>
    have t (c) (m : c ∈ A) := b c (List.mem_cons_of_mem a m)
    have s := b _ List.mem_cons_self
    rw [zsum_cons]
    rcases List.mem_cons.mp z with v|v <;> rcases List.mem_cons.mp u with p|p
    · exact False.elim (e (v.trans p.symm))
    · have := zsum_member t p
      rw [v];omega
    · have := zsum_member t v
      rw [p];omega
    · have := ih v p t
      omega

end Ternary.Owlet
