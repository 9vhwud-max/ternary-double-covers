import Ternary.PartnerCube

/-! Four linear prices and the special case of a half-full five-cube.
All finite comparisons here are evaluated in the Lean kernel. -/
namespace Ternary.Active.Refine.Foot.Partner
open Lower Chart SupportCode

private theorem prices {k d C : Nat} (h : d ≤ 5) (hk : k ≤ 2^(5-d))
    (hc : (2*k)*(5-d) ≤ C + 2^(5-d)*(5-d)) :
    k*d ≤ C+k+4 ∧ 2*(k*d) ≤ C+k+12 ∧ 2*(k*d) ≤ C+16 ∧ 3*(k*d)+k ≤ C+32 := by
  rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at hk hc <;> omega

private theorem half {k d C : Nat} (h : d ≤ 5) (hk : k ≤ 2^(5-d))
    (hc : (2*k)*(5-d) ≤ C + 2^(5-d)*(5-d))
    (he : 63 ≤ cap (16-k)+C+2*(k*d)) : k*d ≤ C+6 := by
  have bad : k*d ≤ C+6 ∨ (d=1 ∧ (k=7 ∨ k=8)) ∨ (d=2 ∧ k=4) := by
    rcases (show d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [Nat.reduceSub,Nat.reducePow,Nat.reduceMul] at hk hc <;> omega
  rcases bad with ok | ⟨rfl,rfl|rfl⟩ | ⟨rfl,rfl⟩
  · exact ok
  all_goals simp only [Nat.reduceSub,show cap 9 = 26 by decide,show cap 8 = 24 by decide,
    show cap 12 = 40 by decide] at he; omega

private def roof (n : Nat) :=
  let E := if n = 16 then 62 else cap n
  min (E/2) (min ((E+n+28)/4) (min ((E+n+84)/6) (min ((E+112)/6) ((E+224-n)/8))))

private theorem table {n : Nat} (h : n ≤ 32) : 6*roof n ≤ 7*n+44 := by
  have e : ∀ i : Fin 33, 6*roof i.val ≤ 7*i.val+44 := by decide +kernel
  exact e ⟨n,by omega⟩

private theorem grade {n r E : Nat} (h : n ≤ 32) (even : r%2=0) (top : E ≤ cap n)
    (u : r ≤ E) (v : 2*r ≤ E+n+28) (w : 3*r ≤ E+n+84)
    (z : 3*r ≤ E+112) (y : 4*r+n ≤ E+224)
    (special : n = 16 → 63 ≤ E → 2*r ≤ E+42) :
    3*r ≤ 7*n+44 := by
  by_cases m : n = 16 ∧ 63 ≤ E
  · have e := special m.1 m.2
    rw [m.1,show cap 16 = 64 by decide] at top
    omega
  have bound : E ≤ if n = 16 then 62 else cap n := by split <;> omega
  have q : r/2 ≤ roof n := by
    unfold roof
    dsimp only
    exact Nat.le_min.mpr ⟨by omega,Nat.le_min.mpr ⟨by omega,Nat.le_min.mpr
      ⟨by omega,Nat.le_min.mpr ⟨by omega,by omega⟩⟩⟩⟩
  have := table h
  omega

theorem cost {s : Mask} {b : Box 5} {L : List (Box 5)} {r : Nat}
    (h : ∀ x, s x ≤ oddHit x b) (sz : census 1 1 s ≤ 32) (hl : L.length ≤ 7)
    (even : r%2=0) (szc : total L (load s) = census 1 1 s)
    (diff : r ≤ total L (debit s b)) (joint : r + total L (credit s b) ≤ ends (full s)) :
    3*r ≤ 7*census 1 1 s+44 := by
  have pair (c) : apart b c ≤ 5 ∧ load s c ≤ 2^(5-apart b c) := by
    have t := pair_volume (fun _ => 1) (fun _ => Nat.le_refl _) b c
    refine ⟨t.1,Nat.le_trans ?_ t.2⟩
    apply census_mono; intro x
    rw [Nat.one_mul]
    exact Nat.mul_le_mul_right _ (h x)
  have unit (c) := prices (pair c).1 (pair c).2 (overlap_cost h c)
  have p := total_le L _ _ (fun c _ => (unit c).1)
  have q := total_le L _ _ (fun c _ => (unit c).2.1)
  have u := total_le L _ _ (fun c _ => (unit c).2.2.1)
  have v := total_le L _ _ (fun c _ => (unit c).2.2.2)
  simp only [total_plus,total_const,total_scale,szc] at p q u v
  have d : r ≤ total L (fun c => load s c * apart b c) := diff
  refine grade sz even (bounded b s h sz) (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_
  intro n e
  have other (c) : load s c * apart b c ≤ credit s b c + 6 := by
    have k := erase_cost h sz c
    rw [n,debit] at k
    exact half (pair c).1 (pair c).2 (overlap_cost h c) (Nat.le_trans e k)
  have j := total_le L _ _ (fun c _ => other c)
  rw [total_plus,total_const] at j
  omega

end Ternary.Active.Refine.Foot.Partner
