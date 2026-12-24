import Ternary.IbisMatched

/-! At weight four a full row and a change at the opposite end need at least four triples. -/
namespace Ternary.Ibis
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z} {f : Fin d → Fin d}

theorem hot_change (P : Block L s i j) (Q : Block L s j i) (H : Hub L s o)
    (p : Xij L i j = 4) (ik : i ≠ k) (jk : j ≠ k)
    (h : Hot L o i j k) (c : Change L o j i k) : 4 ≤ Sora.count L i j k := by
  obtain ⟨v,hv,t⟩ := h
  have a := P.full_size H ik jk (Q.out k ik.symm) hv t
  have b := split_total L (pair i j) i v
  rw [P.degree H v hv,pair_total L P.ne,p] at b
  have r := Q.change_forces H jk ik (P.out k jk.symm) c v
  have q := drop_hit L (cube j i k) j i (o j) v
  rw [pair_flip j i] at r
  unfold band at r
  rw [cube12 j i] at r q
  have := split_total L (cube i j k) i v
  unfold Sora.count; omega

theorem price_pos (P : Block L s i j) (Q : Block L s j i) (H : Hub L s o)
    (p : Xij L i j = 4) (ik : i ≠ k) (jk : j ≠ k) :
    (price L o i j k = 1 → 2 ≤ Sora.count L i j k) ∧
    (price L o i j k = 2 → 3 ≤ Sora.count L i j k) ∧
    (price L o i j k = 2 → price L o j i k ≠ 0 → 4 ≤ Sora.count L i j k) := by
  have a := P.hot_size H ik jk (Q.out k ik.symm)
  have b := P.change_size H ik jk (Q.out k ik.symm)
  have t := P.twin_size H ik jk (Q.out k ik.symm) Q
  have u := hot_change P Q H p ik jk
  unfold price
  split
  · next h =>
      refine ⟨by omega,fun _ => a h,fun _ z => ?_⟩
      split at z
      · next q => exact t h q
      split at z
      · next c => exact u h c
      contradiction
  split
  · next g => have := b g; omega
  omega

def side (a : Bool) (p : Nat) : Nat := if p=2 ∨ p=1 ∧ a=true then 1 else 0

def charge (x y z : Nat) :=
  5*(x+y+z) + (x+y)%2 + (x+z)%2 + (y+z)%2

theorem two_prices (p q t : Nat) (a : Bool) (x : p ≤ 2) (y : q ≤ 2)
    (u : p=1 → 2 ≤ t) (v : p=2 → 3 ≤ t) (w : p=2 → q ≠ 0 → 4 ≤ t)
    (r : q=1 → 2 ≤ t) (s : q=2 → 3 ≤ t) (h : q=2 → p ≠ 0 → 4 ≤ t) :
    charge (side a p) (side a q) 0 + charge (side (!a) p) (side (!a) q) 0 ≤ 6*t := by
  rcases show p=0 ∨ p=1 ∨ p=2 by omega with rfl|rfl|rfl <;>
    rcases show q=0 ∨ q=1 ∨ q=2 by omega with rfl|rfl|rfl <;>
    cases a <;> simp [charge,side] <;> omega

end Ternary.Ibis
