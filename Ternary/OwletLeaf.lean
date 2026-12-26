import Ternary.OwletQuadrant

/-! Leaves and their only possible centre. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

/-- A leaf has an actual positive occurrence taking both nonroot
letters in the indicated axis. -/
def Leaf (L : List (Item d)) (r : Point d) (m : Word Bool d) (i : Fin d) :=
  ∃ a ∈ L, 0 < bid r m a ∧ Bridge r a i

/-- At a paid vertex the four units have four different occurrences
(counted with multiplicity). -/
def Paid (L : List (Item d)) (r : Point d) (m : Word Bool d) :=
  pop m % 2 = 1 ∧ ∀ a ∈ L, bid r m a ≤ 1

theorem Leaf.up (e : Leaf L r m i) : axis m i = true := by
  obtain ⟨a,_,v,b⟩ := e
  exact (bridge_active b v).1

theorem Leaf.odd (e : Leaf L r m i) (h : Punctured L r) : pop m % 2 = 1 := by
  obtain ⟨a,z,v,_⟩ := e
  exact odd_of_live h z v

theorem Leaf.not_paid (e : Leaf L r m i) : ¬Paid L r m := by
  obtain ⟨a,z,v,b⟩ := e
  intro p
  have := (bridge_active b v).2.1
  have := p.2 a z
  omega

theorem Leaf.vanish (e : Leaf L r m i) (k : 2 ≤ d) (h : Punctured L r) (p : i ≠ j) :
    freq L r m (cross r i j) = 0 := by
  obtain ⟨a,z,v,b⟩ := e
  have t := (bridge_left k h z b v).1
  have n : hue r i a = 0 := (bridge_iff (h.clean a z)).2 b
  have q : hue r j a ≠ 0 := fun f => p (sole (h.clean a z) t b
    ((bridge_iff (h.clean a z)).1 f))
  rw [fixed_pair h z t i j q,n,Int.zero_mul,Int.mul_zero]

theorem Leaf.blocks (u : Leaf L r m i) (y : b ∈ L) (s : bid r m b = 2)
    (k : 2 ≤ d) (h : Punctured L r) : Bridge r b i := by
  obtain ⟨a,z,p,t⟩ := u
  have g := (bridge_left k h z t p).1
  have w : hue r i a = 0 := (bridge_iff (h.clean a z)).2 t
  apply (bridge_iff (h.clean b y)).1
  apply Classical.byContradiction
  intro x
  have n : a ≠ b := by intro c;rw [c] at w;contradiction
  have a' := hue_set r i b
  have err (p : Int) (hp : p = -1 ∨ p = 1) :
      bid r m a + p*(hue r i a * bid r m a) +
      (bid r m b + p*(hue r i b * bid r m b)) ≤ 4 := by
    let F (c : Item d) := bid r m c + p*(hue r i c * bid r m c)
    have pos (c) (l : c ∈ L) : 0 ≤ F c := by
      have := (legal h m l).1
      unfold F
      rcases hue_set r i c with t|t|t <;> rw [t] <;> rcases hp with rfl|rfl <;> omega
    have sum : zsum L F = 4 := by
      have b := balance_one h m i
      unfold freq at b
      have k := odd_of_live h z (show 0 < bid r m a by omega)
      unfold F; rw [zsum_plus,z_scale,b,Int.mul_zero,Int.add_zero,sum_four h,k];decide
    rw [← sum]
    exact z_pair z y n pos
  have c := err 1 (by decide)
  have b' := err (-1) (by decide)
  rw [w,g,s] at c b'
  omega

theorem Leaf.unique (u : Leaf L r m i) (v : Leaf L r m j)
    (k : 2 ≤ d) (h : Punctured L r) : i = j := by
  obtain ⟨b,y,q,f⟩ := v
  have g := (bridge_left k h y f q).1
  exact sole (h.clean b y) g (u.blocks y g k h) f

end Ternary.Owlet
