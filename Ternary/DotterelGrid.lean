import Ternary.DotterelDraw

namespace Ternary.Dotterel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {d n m r q k : Nat}
open Plover Heron Brant Cormorant

/-! Count complete partite grids using two finite averages. -/

section
section
theorem and_test (p t : Prop) : test (p ∧ t)=test p * test t := by
  classical
  by_cases hp : p
  · rw [yes hp,Nat.one_mul,and_iff_right hp]
  · rw [no hp,Nat.zero_mul,no (fun h => hp h.1)]

theorem test_pos {p : Prop} (h : 0<test p) : p := by
  classical
  by_cases a : p
  · exact a
  rw [no a] at h; omega

theorem all_draws (X : List α) (f : α → Prop) (n : Nat) :
    total (sample n X) (fun t => test (∀ i ∈ t, f i)) =
      (total X (fun i => test (f i)))^n := by
  induction n with
  | zero => simp [sample_empty,yes]
  | succ n ih =>
    rw [sample_sum,Nat.pow_succ,Nat.mul_comm]
    simp only [List.forall_mem_cons,and_test,total_scale,ih,scale_back]

def Complete (P : List α → Prop) (A : List (List α)) := ∀ t ∈ paths A, P t

noncomputable def amount (X : List α) (r : Nat) (P : List α → Prop) :=
  total (sample r X) (fun t => test (P t))

noncomputable def blocks (X : List α) (r q : Nat) (P : List α → Prop) :=
  total (sample r (sample q X)) (fun A => test (Complete P A))

theorem front (P : List α → Prop) (x : List α) (A : List (List α)) :
    Complete P (x::A) ↔ ∀ i ∈ x, Complete (fun t => P (i::t)) A := by
  constructor
  · exact fun h i hi t ht => h _ (prepend hi ht)
  intro h t ht
  obtain ⟨i,hi,s,hs,rfl⟩ := paths_cons.mp ht
  exact h _ hi s hs

noncomputable def leaders (X : List α) (P : List α → Prop) (A : List (List α)) :=
  total X (fun i => test (Complete (fun t => P (i::t)) A))

theorem lead_sum (X : List α) (P : List α → Prop) (r q : Nat) :
    total (sample r (sample q X)) (leaders X P)=
      total X (fun i => blocks X r q (fun t => P (i::t))) := by
  unfold leaders blocks
  exact transpose _ _ (fun A i => test (Complete (fun t => P (i::t)) A))

theorem block_sum (X : List α) (P : List α → Prop) (r q : Nat) :
    blocks X (r+1) q P =
      total (sample r (sample q X)) (fun A => (leaders X P A)^q) := by
  unfold blocks leaders
  rw [sample_sum,transpose]
  apply equal_on
  intro A _
  simp only [front]
  exact all_draws X (fun i => Complete (fun t => P (i::t)) A) q

theorem lead_step (X : List α) (P : List α → Prop) (r : Nat) (hq : 0<q) :
    (X.length^q)^r * (total X (fun i => blocks X r q (fun t => P (i::t))))^q ≤
    ((X.length^q)^r)^q * blocks X (r+1) q P := by
  have h := pool_moment (sample r (sample q X)) (leaders X P) hq
  rw [sample_card,sample_card,lead_sum,←block_sum] at h
  exact h

theorem moment_lift (X : List α) (f g : α → Nat) (D B : Nat)
    (hk : 0<k) (h : ∀ i, D*(f i)^k ≤ B^k*g i) :
    X.length*D*(total X f)^k ≤ (X.length*B)^k * total X g := by
  have a := Nat.mul_le_mul_left D (pool_moment X f hk)
  have b := total_le X _ _ (fun i _ => h i)
  rw [total_scale,total_scale] at b
  rw [Nat.mul_pow,Nat.mul_comm X.length D,Nat.mul_assoc D X.length]
  apply Nat.le_trans a
  rw [←Nat.mul_assoc,Nat.mul_comm D,Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ b

theorem lift_grid {D B g z h : Nat} (hd : 0<D)
    (hu : d*D*z^k ≤ B^k*h)
    (hl : D*h^q ≤ D^q*g) :
    d^q*D*z^(k*q) ≤ B^(k*q)*g := by
  have e := Nat.mul_le_mul_left D (Nat.pow_le_pow_left hu q)
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at e
  have f := Nat.mul_le_mul_left ((B^k)^q) hl
  apply Nat.le_of_mul_le_mul_left _ (show 0<D^q from Nat.pow_pos hd)
  rw [Nat.pow_mul,Nat.pow_mul]
  exact calc
    _ = D * (d^q * D^q * (z^k)^q) := by ac_rfl
    _ ≤ D * ((B^k)^q * h^q) := e
    _ = (B^k)^q * (D * h^q) := by ac_rfl
    _ ≤ (B^k)^q * (D^q * g) := f
    _ = _ := by ac_rfl

/-- Every relation has at least its independent density to the grid volume. -/
theorem supersaturation (X : List α) (P : List α → Prop) (r : Nat)
    (hx : 0<X.length) (hq : 0<q) :
    X.length^(q*r)*(amount X r P)^(q^r) ≤
      (X.length^r)^(q^r)*blocks X r q P := by
  induction r generalizing P with
  | zero => simp [amount,blocks,sample_empty,Complete,paths]
  | succ r ih =>
    have e := moment_lift X (fun i => amount X r (fun t => P (i::t)))
      (fun i => blocks X r q (fun t => P (i::t)))
      ((X.length^q)^r) (X.length^r) (Nat.pow_pos hq)
      (fun i => by rw [←Nat.pow_mul]; exact ih _)
    have me : total X (fun i => amount X r (fun t => P (i::t)))=amount X (r+1) P :=
      (sample_sum r X (fun t => test (P t))).symm
    rw [me] at e
    have a := lift_grid (Nat.pow_pos (Nat.pow_pos hx)) e (lead_step X P r hq)
    rw [←Nat.pow_mul,Nat.mul_comm X.length (X.length^r),←Nat.pow_succ] at a
    rw [Nat.mul_succ,Nat.add_comm (q*r),Nat.pow_add,Nat.pow_succ q]
    exact a
end
end

end Ternary.Dotterel
