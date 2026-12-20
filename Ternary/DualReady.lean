import Ternary.DualFloor

/-! Filter a common edge product by compatibility of several completions
at a single window. No need to know the island, tariff or line counts
to apply this test. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier
variable {b c : Box d}

private def common (s t : Side) :=
  sum4 (fun u => (overlap u s%2) * (overlap u t%2))

private theorem common_width (s t : Side) :
    common s t ≤ if s=t then 2 else 1 := by
  cases s with
  | one a | omitOne a =>
    cases t with
    | one b | omitOne b => revert a b; decide

private theorem factor_hit (b : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b = (overlap u b.1%2) * oddHit x b.2 := by
  change overlap u b.1 * vol x b.2 % 2 = _
  rw [Nat.mul_mod]
  unfold oddHit
  have z : overlap u b.1%2=0 ∨ overlap u b.1%2=1 := by omega
  rcases z with e|e <;> simp [e]

private theorem factor_both (b c : Box (d+1)) (u : Cut) (x : Window d) :
    oddHit (d:=d+1) (u,x) b * oddHit (d:=d+1) (u,x) c =
      ((overlap u b.1%2)*(overlap u c.1%2)) * (oddHit x b.2*oddHit x c.2) := by
  rw [factor_hit,factor_hit c]
  ac_rfl

theorem overlap_size (b c : Box d) :
    dist b c ≤ d ∧ census 1 1 (fun x => oddHit x b * oddHit x c) ≤ 2^(d-dist b c) := by
  induction d with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ d ih =>
    obtain ⟨lo,up⟩ := ih b.2 c.2
    have e : dist b c = (if b.1=c.1 then 0 else 1) + dist b.2 c.2 := rfl
    have prod : census 1 1 (fun x => oddHit x b * oddHit x c) =
        common b.1 c.1 * census 1 1 (fun x => oddHit x b.2 * oddHit x c.2) := by
      rw [census,←census_mul]
      apply congrArg (census 1 1)
      funext x
      simp only [factor_both,common,sum4,sum3,Nat.one_mul,Nat.add_mul]
    have f := Nat.mul_le_mul (common_width b.1 c.1) up
    rw [e,prod]
    by_cases same : b.1=c.1
    · rw [ite_eq_left same,Nat.zero_add]
      rw [ite_eq_left same] at f
      refine ⟨by omega,?_⟩
      rw [show d+1-dist b.2 c.2=d-dist b.2 c.2+1 by omega,Nat.pow_succ,Nat.mul_comm _ 2]
      exact f
    rw [ite_eq_right same]
    rw [ite_eq_right same,Nat.one_mul] at f
    rw [show d+1-(1+dist b.2 c.2)=d-dist b.2 c.2 by omega]
    exact ⟨by omega,f⟩




abbrev Pair (d : Nat) := Box d × Box d

def Ready (L : List (Box d)) (p : Pair d) (x : Window d) (n : Nat) :=
  ∃ k, 4 ≤ sumI (splitAxes L p.1 p.2 k) ∧
    n ≤ sumI (Carrier.support L x p.1 p.2 k)

noncomputable def reach (L : List (Box d)) (p : Pair d) (x : Window d) :=
  if Ready L p x 3 then
    (if dist p.1 p.2 = 4 then (if Ready L p x 4 then 40 else 20)
     else if Ready L p x 5 then 80 else if Ready L p x 4 then 52 else 24)
  else 0

noncomputable def bill (L : List (Box d)) (p : Pair d) (x : Window d) :=
  min (quote L p) (reach L p x) * (oddHit x p.1 * oddHit x p.2)

noncomputable def premiumCap (L : List (Box d)) (p : Pair d) :=
  census 1 1 (bill L p)

theorem bill_bound (cov : Double L) (w : Five L) (g : load L x ≠ 0)
    (e : atPoint L x = [b,c]) : load L x ≤ bill L (b,c) x := by
  have u : b ∈ atPoint L x := by simp [e]
  have v : c ∈ atPoint L x := by simp [e]
  simp only [bill,(Foot.Offset.Carrier.marked.mp u).2,(Foot.Offset.Carrier.marked.mp v).2,
    Nat.mul_one]
  refine Nat.le_min.mpr ⟨(rated cov w g e).2,?_⟩
  obtain ⟨z,t,s,j,k⟩ := size_spec w g
  obtain ⟨i,p⟩ : ∃ i, serves L i x := by
    apply Classical.byContradiction; intro no
    have f (j) : vote L x j = 0 := ite_eq_right (fun v => no ⟨j,v⟩)
    rw [crowd,funext f,sumI_zero] at t; omega
  obtain ⟨m,r⟩ := split_bound cov e p
  have h (n : Nat) (l : n ≤ Carrier.stars L x) : Ready L (b,c) x n :=
    ⟨i,Nat.le_trans t m,Nat.le_trans l r⟩
  have a : crowd L x ≤ dist b c := by
    apply sumI_mono; intro j
    by_cases q : serves L j x
    · simp [vote,q,Carrier.split cov e q]
    simp [vote,q]
  have f := bill_size w x
  rw [ite_eq_left z] at f
  simp only [reach,ite_eq_left (h 3 s)]
  by_cases y : Ready L (b,c) x 4
  · rw [ite_eq_left y,ite_eq_left y]
    split
    · exact k (by omega)
    split
    · omega
    rename_i no
    have l : Carrier.stars L x < 5 := Nat.lt_of_not_le fun b => no (h 5 b)
    repeat' first | omega | split at f
  have l : Carrier.stars L x < 4 := Nat.lt_of_not_le fun b => y (h 4 b)
  simp only [ite_eq_right y]
  repeat' first | omega | split | split at f

theorem volume_cap (L : List (Box d)) (p : Pair d) :
    premiumCap L p ≤ Carrier.price L p := by
  have t (x) : bill L p x ≤ quote L p * (oddHit x p.1 * oddHit x p.2) :=
    Nat.mul_le_mul_right _ (Nat.min_le_left _ _)
  have h := census_mono 1 1 t
  rw [census_mul] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (overlap_size p.1 p.2).2)

end Ternary.Active.Refine.Foot.Offset.Dual
