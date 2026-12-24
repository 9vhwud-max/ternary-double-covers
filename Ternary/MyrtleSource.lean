import Ternary.SoraTotals
import Ternary.SparseAxes

/-! Rank-two-free covers saturating the first two ranks in every blank cut. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

/-- The frontier with no support of size two. -/
structure Base (L : List (Box d)) : Prop where
  cov : Double L
  empty : C L 2 = 0
  cost : 3*C L 0 + 2*C L 1 = 18

theorem Base.no_pair (H : Base L) {b : Box d} (hb : b ∈ L) : pairs b ≠ 2 := by
  have p := term hb (fun a => if pairs a = 2 then 1 else 0)
  have e := H.empty
  unfold C at e
  intro q
  simp only [e,q,ite_true] at p
  omega

theorem Base.columns (H : Base L) (ij : i ≠ j) :
    sum3 (Y L i j) = Xi L j := by
  rw [Y_sum L i j ij]
  have p : Xij L i j = 0 := by
    unfold Xij
    rw [ite_eq_right ij]
    exact vanish (fun b hb => by simp [H.no_pair hb])
  rw [p]; omega

def sources (L : List (Box d)) (i : Fin d) (v : Z) :=
  total L fun b => if pairs b = wide b i then touch b i v else 0

def first (L : List (Box d)) (i : Fin d) (v : Z) := sumI fun j => Y L i j v

theorem y_self (L : List (Box d)) (i : Fin d) (v : Z) : Y L i i v = 0 := by
  simp [Y,total_const]

theorem source_sum (L : List (Box d)) (i : Fin d) :
    sum3 (sources L i) = C L 0 + 2*Xi L i := by
  unfold sources C Xi
  rw [sum3tot,← total_scale,← total_plus]
  apply same; intro b _
  have p := side_mass (axis b i)
  change touch b i 0 + touch b i 1 + touch b i 2 = 1 + wide b i at p
  have := wide_bit b i
  have r : wide b i ≤ pairs b := by
    unfold wide
    simpa only [sumI_pairs] using sumI_ge (fun j => isPair (axis b j)) i
  unfold sum3 wide at *
  simp only
  split <;> split <;> split <;> omega

theorem Base.first_sum (H : Base L) (hi : Xi L i = 0) :
    sum3 (first L i) = C L 1 := by
  unfold first sum3
  rw [← sumI_add,← sumI_add,← sum_Xi]
  apply congrArg sumI; funext j
  by_cases ij : i=j
  · subst j; simp [hi,y_self]
  exact H.columns ij

theorem low_mod (h : Double L) : (C L 0 + 2*C L 1) % 4 = 2 := by
  have eq : total L (fun b => 2^pairs b) % 4 = (C L 0 + 2*C L 1) % 4 := by
    clear h
    unfold C
    induction L with
    | nil => rfl
    | cons b l ih =>
      simp only [total_cons]
      match pairs b with
      | 0 => simp; omega
      | 1 => simp; omega
      | n+2 => simp [Nat.pow_add]; omega
  have p : 3^d % 2 = 1 := by rw [Nat.pow_mod]; simp
  rw [volume h] at eq
  omega

theorem child_cost (h : Double L) (i : Fin d) (v : Z) :
    6 ≤ 3*sources L i v + 2*first L i v ∧
    sources L i v % 2 = 0 ∧
    (sources L i v = 0 → ∀ j, Y L i j v ≠ 1) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    let A := restrictList L i v
    have e : sources L i v = C A 0 := by
      unfold sources A C
      rw [restrict_total]
      apply same; intro b _
      rw [pairs_shrink b i]
      unfold wide touch
      grind
    have hA := restrict_double h i v
    have r : (C A 0 + 2*C A 1) % 4 = 2 := low_mod hA
    have f : first L i v = C A 1 := sumY L i v
    have z (q : sources L i v = 0) (j : Fin (d+1)) : Y L i j v ≠ 1 := by
      by_cases ij : i=j
      · subst j; simp [y_self]
      obtain ⟨k,hk⟩ := two_cut L i j ij v
      rw [hk]
      exact Xi_no_one hA (e.symm.trans q) k
    refine ⟨?_,by omega,z⟩
    by_cases q : sources L i v = 0
    · have p : first L i v % 2 = 1 := by omega
      obtain ⟨j,hj⟩ := find_odd (fun j => Y L i j v) p
      have t : Y L i j v ≤ first L i v := sumI_ge (fun j => Y L i j v) j
      have := z q j
      omega
    omega

theorem Base.tight (H : Base L) (hi : Xi L i = 0) (v : Z) :
    (sources L i v = 2 ∧ first L i v = 0) ∨ (sources L i v = 0 ∧ first L i v = 3) := by
  have a := H.cost
  have b := source_sum L i
  have c := H.first_sum hi
  have p := (child_cost H.cov i 0).1
  have q := (child_cost H.cov i 1).1
  have r := (child_cost H.cov i 2).1
  rw [hi,Nat.mul_zero,Nat.add_zero] at b
  rw [← b,← c] at a
  unfold sum3 at a
  have hv : 3*sources L i v + 2*first L i v = 6 := by
    clear b c
    rcases three v with rfl|rfl|rfl <;> omega
  have := (child_cost H.cov i v).2.1
  clear a b c p q r
  omega

theorem Base.ytype (H : Base L) (hi : Xi L i = 0) (j : Fin d) (v : Z) :
    Y L i j v = 0 ∨ Y L i j v = 3 := by
  have f : Y L i j v ≤ first L i v := sumI_ge (fun j => Y L i j v) j
  rcases H.tight hi v with b|b
  · omega
  obtain ⟨k,hk⟩ := find_odd (fun k => Y L i k v) (show first L i v % 2 = 1 by omega)
  have r := (child_cost H.cov i v).2.2 b.1 k
  by_cases jk : j=k
  · subst k; omega
  have p : Y L i j v + Y L i k v ≤ first L i v := sum_two_le (fun j => Y L i j v) jk
  omega

end Ternary.Myrtle
