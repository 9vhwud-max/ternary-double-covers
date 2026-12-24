import Ternary.MyrtleSteiner

/-! Volume modulo sixteen and the existence of a blank pivot. -/
namespace Ternary.Myrtle
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem sixteen (L : List (Box d)) :
    total L (fun b => 2^pairs b) % 16 =
      (C L 0 + 2*C L 1 + 4*C L 2 + 8*C L 3) % 16 := by
  unfold C
  induction L with
  | nil => rfl
  | cons b l ih =>
    simp only [total_cons]
    match pairs b with
    | 0 => simp; omega
    | 1 => simp; omega
    | 2 => simp; omega
    | 3 => simp; omega
    | n+4 => simp [Nat.pow_add]; omega

theorem parity3 (d : Nat) : 3^d % 8 = if d%2=0 then 1 else 3 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    split <;> split <;> omega

theorem Base.parities (H : Base L) :
    (C L 0 = 0 ∧ C L 1 = 9 ∧ d%2 = 0 ∧ C L 3%2 = 0) ∨
    (C L 0 = 2 ∧ C L 1 = 6 ∧ d%2 = 1 ∧ C L 3%2 = 1) ∨
    (C L 0 = 4 ∧ C L 1 = 3 ∧ d%2 = 0 ∧ C L 3%2 = 1) ∨
    (C L 0 = 6 ∧ C L 1 = 0 ∧ d%2 = 1 ∧ C L 3%2 = 0) := by
  have t := sixteen L
  rw [volume H.cov,H.empty] at t
  have h := H.cost
  have p := parity3 d
  have q : C L 0 = 0 ∨ C L 0 = 2 ∨ C L 0 = 4 ∨ C L 0 = 6 := by omega
  rcases q with q|q|q|q
  · left; split at p <;> omega
  · right; left; split at p <;> omega
  · right; right; left; split at p <;> omega
  · right; right; right; split at p <;> omega

theorem blank_half (h : Double L) (ha : C L 0 = 0) : 2*axes L ≤ C L 1 := by
  rw [← sum_Xi,axes,← sumI_mul]
  apply sumI_mono; intro j
  have := Xi_no_one h ha j
  unfold loud; split <;> omega

theorem Base.neighbor (H : Base L) (p : C L 0 = 2) (a : Xi L i = 1) :
    ∃ j, 3 ≤ Xi L j := by
  obtain ⟨v,hv⟩ : ∃ v, sources L i v = 0 := by
    have r := source_sum L i
    unfold sum3 at r
    have := (child_cost H.cov i 0).2.1
    have := (child_cost H.cov i 1).2.1
    by_cases x : sources L i 0 = 0
    · exact ⟨0,x⟩
    by_cases y : sources L i 1 = 0
    · exact ⟨1,y⟩
    exact ⟨2,by omega⟩
  have f : first L i v % 2 = 1 := by
    cases d with
    | zero => exact Fin.elim0 i
    | succ d =>
      have e : sources L i v = C (restrictList L i v) 0 := by
        unfold sources C; rw [restrict_total]
        apply same; intro b _
        rw [pairs_shrink b i]
        unfold wide touch; grind
      have := low_mod (restrict_double H.cov i v)
      unfold first; rw [sumY]; omega
  obtain ⟨j,hj⟩ := find_odd (fun j => Y L i j v) f
  have ij : i ≠ j := by intro z; subst j; rw [y_self] at hj; contradiction
  have := (child_cost H.cov i v).2.2 hv j
  have t := sum3ge (Y L i j) v
  rw [H.columns ij] at t
  exact ⟨j,by omega⟩

theorem Base.enough (H : Base L) (hd : 5 ≤ d) : 0 < blanks L := by
  have g := partition L
  rcases H.parities with a|a|a|a
  · have := blank_half H.cov a.1; omega
  · by_cases pos : 0 < blanks L
    · exact pos
    have q (i) : 1 ≤ Xi L i := by
      have p := sumI_ge (quiet L) i
      change quiet L i ≤ blanks L at p
      unfold quiet at p; split at p <;> omega
    obtain ⟨i,hi⟩ : ∃ i, Xi L i = 1 := by
      apply Classical.byContradiction; intro e
      have s := sumI_mono (f := fun _ : Fin d => 2*1) (g := Xi L)
        (fun i => by have p : Xi L i ≠ 1 := fun u => e ⟨i,u⟩; have := q i; omega)
      rw [sumI_mul,sumOne,sum_Xi] at s; omega
    obtain ⟨j,hj⟩ := H.neighbor a.1 hi
    have s := sumI_mono (f := fun i : Fin d => 1+2*(if i=j then 1 else 0)) (g := Xi L)
      (fun i => by have := q i; by_cases e : i=j <;> simp [e] <;> grind)
    rw [sumI_add,sumI_mul,sumI_delta,sumOne,sum_Xi] at s; omega
  · have := axis_upper L; omega
  · have := axis_upper L; omega

end Ternary.Myrtle
