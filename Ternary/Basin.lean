import Ternary.BasinPool
import Ternary.CascadeSelect
import Ternary.IslandPrice

/-! Strict compensation across arbitrary unions of deficient islands. -/
namespace Ternary.Active.Refine.Cascade
open Lower Chart
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop} {B K : Window d → Nat}

/-- A charge at a patched positive site is paid only once even when
several residual lines use it. -/
theorem stability (cov : Double L) (u : Setup L A B) :
    4381128 * 4^d ≤ 4374528 * (2^d * L.length) + 1024 * census 1 1 (penalty L A B w) := by
  obtain ⟨M,p⟩ := pick cov u
  have r := pooled (t:=Foot.degree M) cov u.five (complement L A B) p.run.off
    (fun a z => bound_box cov u p a z) (second cov p u.five)
  have q := Nat.le_trans (combine_paid cov u p w) (Nat.add_le_add_right r _)
  have a := all_words A w
  rw [u.five] at a
  have e : 18 * (4^5 * census 1 1 (fun x => w (h A x))) = 4381128 * 4^d := by
    rw [a,Nat.mul_left_comm,value,Nat.mul_comm]
  rw [←e]
  rw [Nat.mul_right_comm (2^d) 4272 L.length] at q
  omega

theorem ratio (cov : Double L) (u : Setup L A) :
    182547 * 2^d ≤ 182272 * L.length := by
  have a := stability cov u
  have z : penalty L A (fun _ => 0) w = (fun _ => 0) := by funext; simp [penalty]
  rw [z,census_const,Nat.zero_mul,Nat.mul_zero,Nat.add_zero] at a
  rw [show 4^d = 2^d * 2^d by rw [←Nat.mul_pow],
      Nat.mul_left_comm 4381128, Nat.mul_left_comm 4374528] at a
  have := Nat.le_of_mul_le_mul_left a (Nat.two_pow_pos _)
  omega

theorem strict (cov : Double L) (u : Setup L A) : 2^d < L.length := by
  have := ratio cov u
  have := Nat.two_pow_pos d
  omega

theorem sink_five (cov : Double L) (five : size A = 5)
    (dag : ∀ i, A i → sumI (band L A i) ≤ 3)
    (tied : ∀ i j, ¬A i → ¬A j → rank L i = rank L j)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    182547 * 2^d ≤ 182272 * L.length :=
  ratio cov (Setup.of_sink cov five dag tied sink)

/-- A quantitative necessary obstruction, also when S is not a sink. -/
theorem costly (cov : Double L) (u : Setup L A B) (sm : L.length ≤ 2^d) :
    825 * 4^d + 546816 * (2^d * (2^d-L.length)) ≤ 128 * census 1 1 (penalty L A B w) := by
  have a := stability cov u
  have b := Nat.mul_le_mul_left (2^d) sm
  rw [Nat.mul_sub]
  rw [show 4^d = 2^d * 2^d by rw [←Nat.mul_pow]] at *
  omega

def outside (K : Window d → Nat) (x : Window d) := 1-K x

theorem partition (binary : ∀ x, K x ≤ 1) (f : Window d → Nat) :
    subtotal K f + subtotal (outside K) f = census 1 1 f := by
  unfold subtotal
  rw [←census_add]
  apply congrArg (census 1 1)
  funext x
  rw [←Nat.add_mul,outside,Nat.add_sub_of_le (binary x),Nat.one_mul]

/-- K may be the union of *all* deficient islands. Positivity of the
margin is uniform; overlapping uses of the same exterior are unnecessary. -/
theorem compensation (cov : Double L) (u : Setup L A) (binary : ∀ x, K x ≤ 1)
    (loss : subtotal K (count L) ≤ subtotal K (fun _ => 1)) :
    182272 * (subtotal K (fun _ => 1) - subtotal K (count L)) + 275 * 4^d ≤
      182272 * (subtotal (outside K) (count L) - subtotal (outside K) (fun _ => 1)) := by
  have b := Nat.mul_le_mul_left (2^d) (ratio cov u)
  rw [Nat.mul_left_comm _ 182547,Nat.mul_left_comm _ 182272,←Nat.mul_pow,show 2 * 2 = 4 by decide] at b
  have n := partition binary (count L)
  rw [census_count] at n
  have a := partition binary (fun _ => 1)
  rw [census_const,Nat.one_mul] at a
  change _ = 4^d at a
  omega

private theorem along {i j : Fin d} (p : Path L i j) : rank L i ≤ rank L j := by
  induction p with
  | nil => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (ordered _ _ e)

/-- Graph-only version: specify one vertex of a terminal SCC instead
of a rank function or a partition of the coordinates. -/
theorem terminal (cov : Double L) (i : Fin d) (five : sumI (component L i) = 5)
    (small : ∀ j, component L i j = 0 → sumI (component L j) ≤ 3)
    (sink : ∀ j k, component L i j = 1 → component L i k = 0 → ¬ changes L j k) :
    182547 * 2^d ≤ 182272 * L.length ∧
    ∀ K, (∀ x, K x ≤ 1) → subtotal K (count L) ≤ subtotal K (fun _ => 1) →
      182272 * (subtotal K (fun _ => 1) - subtotal K (count L)) + 275 * 4^d ≤
        182272 * (subtotal (outside K) (count L) - subtotal (outside K) (fun _ => 1)) := by
  classical
  let A := fun j => component L i j = 0
  have mark (j) (a : ¬ A j) : component L i j = 1 ∧ rank L i = rank L j := by
    unfold A component at a
    unfold component; split
    · rename_i p
      exact ⟨rfl,Nat.le_antisymm (along p.1) (along p.2)⟩
    · rename_i p; simp [p] at a
  have fs : size A = 5 := by
    rw [←five,size]; apply congrArg sumI
    funext j
    by_cases b : A j
    · rw [ite_eq_right (by exact fun u => u b)]; exact Eq.symm b
    rw [ite_eq_left b,(mark j b).1]
  have dag (j) (a : A j) : sumI (band L A j) ≤ 3 := by
    apply Nat.le_trans _ (small j a)
    apply sumI_mono; intro k
    unfold band; split <;> omega
  have u := Setup.of_sink cov fs dag
    (fun j k a b => (mark j a).2.symm.trans (mark k b).2)
    (fun j k a b => sink j k (mark j a).1 b)
  exact ⟨ratio cov u,fun _ => compensation cov u⟩

end Ternary.Active.Refine.Cascade
