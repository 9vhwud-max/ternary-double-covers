import Ternary.MerganserMoments

namespace Ternary.Merganser
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {b : Box d}
open Plover Loon

/-! A union bound for atypical star counts and pair ranks. -/

section
def gap (x y : Nat) := (x-y)+(y-x)

theorem gap_power (x y : Nat) : (gap x y)^4 = fourth x y := by
  unfold gap fourth
  rcases Nat.le_total x y with h|h <;> simp [Nat.sub_eq_zero_of_le h]

theorem split_rank {k : Nat} (hk : k≤d) (s : Nat) :
    gap d (2*k) ≤ gap d (4*s)+2*gap (d-k) (2*s) := by
  unfold gap
  omega

theorem convex (a b : Nat) : (a+2*b)^4 ≤ 27*(a^4+2*b^4) := by
  rcases Nat.le_total a b with h|h <;>
    obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h <;>
    rw [hx] <;> grind

theorem expense (L : List (Box d)) (v : Window d) (b : Box d) (hb : b ∈ units L v) :
    (gap d (2*pairs b))^4 ≤ 27*(fourth d (4*stars v)+2*variation L v) := by
  have ht := Nat.le_trans
    (Nat.pow_le_pow_left (split_rank (pairs_le b) (stars v)) 4) (convex _ _)
  rw [gap_power d (4*stars v),gap_power (d-pairs b) (2*stars v)] at ht
  have he := total_at (fun a => boxLoss d (pairs a) (stars v)) hb
  unfold boxLoss at he
  unfold variation boxLoss
  omega

/-- A position is erased for an unusual number of stars or for
even *one* mark with an unusual pair rank. -/
noncomputable def blur (h : Nat) (L : List (Box d)) (v : Window d) : Nat := by
  classical
  exact if h < gap d (4*stars v) ∨ ∃ b ∈ units L v, h < gap d (2*pairs b) then 1 else 0

theorem sharp {h : Nat} (hv : blur h L v = 0) :
    gap d (4*stars v) ≤ h ∧ ∀ b ∈ units L v, gap d (2*pairs b) ≤ h := by
  classical
  simpa [blur] using hv

theorem charge (h : Nat) (L : List (Box d)) (v : Window d) :
    h^4 * blur h L v ≤ 27*(fourth d (4*stars v)+2*variation L v) := by
  unfold blur
  split
  · next he =>
    rw [Nat.mul_one]
    rcases he with hw|⟨b,hb,hw⟩
    · have ht := Nat.pow_le_pow_left (Nat.le_of_lt hw) 4
      rw [gap_power] at ht
      omega
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hw) 4) (expense L v b hb)
  · simp

theorem window_tail (h : Nat) (L : List (Box d)) :
    h^4 * census 1 1 (blur h L) ≤ d^2*(729*4^d + 162*2^d*L.length) := by
  have ht := census_mono 1 1 (charge h L)
  rw [census_mul,census_mul,census_add,census_mul] at ht
  have := all_fourth d
  have := variation_bound L
  grind

theorem bounded_tail {c : Nat} (h : Nat) (hm : L.length ≤ c*2^d) :
    h^4 * census 1 1 (blur h L) ≤ (729 + 162*c)*d^2*4^d := by
  have ht := window_tail h L
  have hw := Nat.mul_le_mul_left (d^2*(162*2^d)) hm
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at ht ⊢
  grind
end

end Ternary.Merganser
