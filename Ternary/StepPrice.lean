import Ternary.Layers
import Ternary.Charging

/-!
# A nonlinear price on productive endpoints

Split a type-dependent budget equally over the productive directions.
The common scale 840 removes denominators at ranks up to eight.
-/
namespace Ternary.Chart.Step
open Lower

def score (k : Nat) : Nat :=
  [0,8400,12600,18900,25200,30240,36000,42000,47250].getD k (15120*k)

def share (k r : Nat) := score k / r

private theorem small : ∀ k : Fin 9, 5040*k.val ≤ score k.val := by decide +kernel

private theorem large {k : Nat} (h : 9 ≤ k) : score k = 15120*k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm 9]
  rfl

theorem floor (k : Nat) : 5040*k ≤ score k := by
  by_cases hk : 9 ≤ k
  · rw [large hk]; omega
  · exact small ⟨k, by omega⟩

theorem share_floor (k r : Nat) (hr : 0 < r) (h : r ≤ k) : 5040 ≤ share k r :=
  (Nat.le_div_iff_mul_le hr).mpr (Nat.le_trans (Nat.mul_le_mul_left _ h) (floor k))

private theorem high (k r : Nat) (hr : 0 < r) (h : r ≤ k) (hk : 9 ≤ k) :
    15120 ≤ share k r := by
  rw [share, large hk]
  exact (Nat.le_div_iff_mul_le hr).mpr (Nat.mul_le_mul_left _ h)

private theorem monotonic : ∀ a b : Fin 9, a.val ≤ b.val → score a.val ≤ score b.val := by
  decide +kernel

-- When a is smallest the other two types are both at least this large.
private def lower (a x y z : Nat) := max (max a z) (x+y+z-1-a)

set_option maxHeartbeats 3000000 in
private theorem check : ∀ a x y z : Fin 9,
    0 < x.val → 0 < y.val → 0 < z.val → x.val ≤ a.val → y.val ≤ a.val →
    let b := lower a.val x.val y.val z.val
    50400 ≤ share a.val x.val + share b x.val +
      (share a.val y.val + share b y.val) + (share b z.val + share b z.val) := by
  decide +kernel

private theorem ordered {a b c x y z : Nat} (hb : b < 9) (hc : c < 9)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xa : x ≤ a) (ya : y ≤ a) (zb : z ≤ b) (zc : z ≤ c)
    (ab : x+y+z ≤ a+b+1) (ac : x+y+z ≤ a+c+1)
    (h₁ : a ≤ b) (h₂ : a ≤ c) :
    50400 ≤ share a x + share b x + (share a y + share c y) +
      (share b z + share c z) := by
  let u := lower a x y z
  have eu : u ≤ b := by unfold u lower; omega
  have ev : u ≤ c := by unfold u lower; omega
  have hs := check ⟨a, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨z, by omega⟩ hx hy hz xa ya
  have emb : score u ≤ score b := monotonic ⟨u, by omega⟩ ⟨b,hb⟩ eu
  have emc : score u ≤ score c := monotonic ⟨u, by omega⟩ ⟨c,hc⟩ ev
  exact Nat.le_trans hs (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add_left (Nat.div_le_div_right emb) _)
      (Nat.add_le_add_left (Nat.div_le_div_right emc) _))
    (Nat.add_le_add (Nat.div_le_div_right emb) (Nat.div_le_div_right emc)))

theorem triangle {a b c x y z : Nat} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (xa : x ≤ a) (ya : y ≤ a) (xb : x ≤ b) (zb : z ≤ b) (yc : y ≤ c) (zc : z ≤ c)
    (ab : x+y+z ≤ a+b+1) (ac : x+y+z ≤ a+c+1) (bc : x+y+z ≤ b+c+1) :
    50400 ≤ share a x + share b x + (share a y + share c y) +
      (share b z + share c z) := by
  have := share_floor a x hx xa
  have := share_floor a y hy ya
  have := share_floor b x hx xb
  have := share_floor b z hz zb
  have := share_floor c y hy yc
  have := share_floor c z hz zc
  by_cases ha : 9 ≤ a
  · have := high a x hx xa ha
    have := high a y hy ya ha
    omega
  by_cases hb : 9 ≤ b
  · have := high b x hx xb hb
    have := high b z hz zb hb
    omega
  by_cases hc : 9 ≤ c
  · have := high c y hy yc hc
    have := high c z hz zc hc
    omega
  have : (a≤b ∧ a≤c) ∨ (b≤a ∧ b≤c) ∨ (c≤a ∧ c≤b) := by omega
  rcases this with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact ordered (by omega) (by omega) hx hy hz xa ya zb zc ab ac u v
  · have := ordered (by omega) (by omega) hx hz hy xb zb ya yc (by omega) (by omega) u v
    omega
  · have := ordered (by omega) (by omega) hy hz hx yc zc xa xb (by omega) (by omega) u v
    omega

end Ternary.Chart.Step
