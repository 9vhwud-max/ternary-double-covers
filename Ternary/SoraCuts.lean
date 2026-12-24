import Ternary.SoraCore

/-! Parity of simultaneous sections, retaining the third direction. -/
namespace Ternary.Sora
open Lower Chart Joint
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {f : Fin d → Fin d}

def points (L : List (Box d)) (i k : Fin d) (v w : Z) :=
  total L fun b => if pairs b = wide b i + wide b k then touch b i v * touch b k w else 0

def row (L : List (Box d)) (i k j : Fin d) (v w : Z) :=
  total L fun b => if j=i ∨ j=k then 0 else
    if pairs b = wide b i + wide b k + 1 then touch b i v * touch b k w * wide b j else 0

def dots (L : List (Box d)) (i j k : Fin d) (v u w : Z) :=
  total L fun b => if pairs b = wide b i + wide b j + wide b k then
    touch b i v * touch b j u * touch b k w else 0

theorem row_symm (L : List (Box d)) (i k j : Fin d) (v w : Z) :
    row L i k j v w = row L k i j w v := by
  unfold row; apply congrArg (total L); funext b
  simp only [or_comm,Nat.add_comm (wide b i),Nat.mul_comm (touch b i v)]

theorem row_self (L : List (Box d)) (i k j : Fin d) (v w : Z) (hj : j=i ∨ j=k) :
    row L i k j v w = 0 := by simp [row,hj,total_const]

theorem sum_row (L : List (Box d)) (ik : i ≠ k) (v w : Z) :
    sumI (fun j => row L i k j v w) =
      total L (fun b => if pairs b = wide b i + wide b k + 1 then
        touch b i v * touch b k w else 0) := by
  unfold row
  rw [sumI_swap]
  apply congrArg (total L); funext b
  have q := without2 (wide b) ik
  change _ + _ + _ = sumI (fun j => isPair (axis b j)) at q
  rw [sumI_pairs] at q
  by_cases e : pairs b = wide b i + wide b k + 1
  · have r : sumI (fun j => if j=i ∨ j=k then 0 else wide b j) = 1 := by omega
    simp only [e,ite_true]
    have z := sumI_mul (touch b i v * touch b k w)
      (fun j => if j=i ∨ j=k then 0 else wide b j)
    rw [r,Nat.mul_one] at z
    refine Eq.trans ?_ z
    apply congrArg sumI; funext j; split <;> simp_all only [Nat.mul_zero]
  · simp [e,sumI_zero]

private theorem mod_four (L : List (Box d)) :
    total L (fun x => 2^pairs x) % 4 = (C L 0 + 2*C L 1) % 4 := by
  unfold C
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [total_cons]
    match pairs x with
    | 0 => simp; omega
    | 1 => simp; omega
    | n+2 => simp [Nat.pow_add]; omega

theorem cut_mod (h : Double L) (ik : i ≠ k) (v w : Z) :
    (points L i k v w + 2 * sumI (fun j => row L i k j v w)) % 4 = 2 := by
  rw [sum_row L ik]
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨j,hj⟩ := keep i k ik
    cases d with
    | zero => exact Fin.elim0 j
    | succ d =>
      let A := restrictList (restrictList L i v) j w
      have q (n : Nat) : C A n =
          total L (fun b => if pairs b = wide b i + wide b k + n then
            touch b i v * touch b k w else 0) := by
        unfold A C
        rw [restrict_total,restrict_total]
        apply congrArg (total L); funext b
        unfold wide touch
        rw [pairs_shrink b i, pairs_shrink (shrink b i) j,hj]
        grind
      have t := mod_four A
      have e : total A (fun b => 2^pairs b) = 2*3^d :=
        volume (restrict_double (restrict_double h i v) j w)
      have z : ∀ n : Nat, 3^n % 2 = 1 := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
      rw [q,q] at t
      simp only [Nat.add_zero] at t
      unfold points
      have := z d; omega

theorem point_even (h : Double L) (ik : i ≠ k) (v w : Z) :
    points L i k v w % 2 = 0 := by
  have := cut_mod h ik v w; omega

theorem row_odd (h : Double L) (ik : i ≠ k) (v w : Z) (p : points L i k v w = 0) :
    sumI (fun j => row L i k j v w) % 2 = 1 := by
  have := cut_mod h ik v w; omega

theorem realize (g : Fin d → Side) : ∃ b : Box d, ∀ i, axis b i = g i := by
  induction d with
  | zero => exact ⟨(),fun i => Fin.elim0 i⟩
  | succ d ih =>
    obtain ⟨b,hb⟩ := ih (fun i => g i.succ)
    refine ⟨(g 0,b),?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact hb i

theorem dots_even (h : Double L) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (v u w : Z) :
    dots L i j k v u w % 2 = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨a,ha⟩ := keep i j ij
    obtain ⟨c,hc⟩ := keep i k ik
    have ac : a ≠ c := by
      intro e
      subst c
      obtain ⟨b,hb⟩ := realize (fun l => if l=j then .one 0 else .omitOne 0)
      have p := (ha b).symm.trans (hc b)
      simp [hb,jk.symm] at p
    have e : dots L i j k v u w = points (restrictList L i v) a c u w := by
      unfold points dots
      rw [restrict_total]
      apply congrArg (total L); funext b
      unfold wide touch
      rw [pairs_shrink b i,ha,hc]
      grind
    rw [e]; exact point_even (restrict_double h i v) ac u w

end Ternary.Sora
