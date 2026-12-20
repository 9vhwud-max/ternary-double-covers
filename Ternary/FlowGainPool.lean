import Ternary.FlowGainPrice

/-! The exterior account can overdraw at a few positions if it also
saves enough elsewhere. Both collections are pooled via actual boxes. -/
namespace Ternary.Active.Refine.Cascade.Flow
open Lower Chart Outer
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A C : Fin d → Prop} {r : Fin d → Nat}
  {i j : Fin d} {x : Window d} {K : Window d → Nat}

variable {B : Window d → Nat} {M : Fin d → Window d → Nat}

def Guard (L : List (Box d)) (A : Fin d → Prop) (B : Window d → Nat) :=
  ∀ x, count L x = 0 → Keep L A B x = 1 →
    ∃ i, ¬A i ∧ axis x i = none ∧ serves L i x ∧ ∀ u, Keep L A B (put x i u) = 1

noncomputable def pool (A : Fin d → Prop) (f : Window d → Nat) :=
  subtotal (fun x => w (h A x)) f

theorem charges (cov : Double L) (n : Two L A C) (p : Pick L A M B) (r : Fin d → Nat) :
    18*census 1 1 (fun x => w (h A x)) + 2 * pool A (pocket L A C r) =
      census 1 1 (income L A (Outer L A B) (Keep L A B) (Foot.degree M)) +
      census 1 1 (penalty L A B w) + 2 * pool A (toll L A C r) := by
  let X (x) := w (h A x) * active L A x
  let Z (x) := w (h A x) * Y L A x
  have st : Stable L A (fun x => w (h A x)) :=
    fun i x s u => congrArg w (h_outside s.1.1 x u)
  have t : 9*subtotal X (emptyAt L) + pool A (pocket L A C r) =
      7 * subtotal X (occupied L) + pool A (toll L A C r) := exterior cov n st r
  have total : census 1 1 (fun x => w (h A x)) =
      subtotal X (emptyAt L) + subtotal X (occupied L) +
      subtotal Z (emptyAt L) + subtotal Z (occupied L) := by
    unfold subtotal
    rw [←census_add,←census_add,←census_add]
    apply congrArg (census 1 1)
    funext x
    have eq : X x + Z x = w (h A x) := by
      unfold X Z; rw [←Nat.mul_add,outside_odd,Nat.mul_one]
    unfold occupied emptyAt; split <;> omega
  let V (x) := w (h A x) * Keep L A B x
  let F (x) := occupied L x * (w (h A x + 1) * Foot.degree M x)
  let R := income L A (Outer L A B) (Keep L A B) (Foot.degree M)
  have eq : census 1 1 F = 3*subtotal V (emptyAt L) := transfer cov p w
  have row (x) : R x + penalty L A B w x + 18*(V x * emptyAt L x) =
      32*(X x*occupied L x) + 18*(Z x*occupied L x) + 18*(Z x*emptyAt L x) + 6*F x := by
    have a := outside_odd (L:=L) (A:=A) x
    have f : Y L A x = 1-active L A x := rfl
    rcases (show active L A x = 0 ∨ active L A x = 1 by omega) with e|e <;>
      by_cases z : count L x = 0 <;> by_cases b : B x = 0 <;>
      simp [R,income,X,Z,V,F,Keep,Outer,penalty,occupied,emptyAt,z,b,f,e,Nat.mul_assoc] <;> omega
  have agg := congrArg (census 1 1) (funext row)
  simp only [census_add,census_mul] at agg
  unfold subtotal at *
  unfold R at agg
  omega

theorem tariff (cov : Double L) (n : Two L A C) (five : size A = 5)
    (guard : Guard L A B) (r : Fin d → Nat) :
    4381128 * 4^d + 2048 * pool A (pocket L A C r) ≤
    4374528 * (2^d * L.length) + 1024*census 1 1 (penalty L A B w) +
      2048 * pool A (toll L A C r) := by
  obtain ⟨M,p⟩ := pick_guard guard
  have u := pooled (t:=Foot.degree M) cov five (complement L A B) p.run.off
    (fun a z => bound_size cov five p a z) (second cov p five)
  have q := charges cov n p r
  have a := all_words A w
  rw [five] at a
  have e : 18 * (4^5 * census 1 1 (fun x => w (h A x))) = 4381128 * 4^d := by
    rw [a,Nat.mul_left_comm,value,Nat.mul_comm]
  rw [←e]
  rw [Nat.mul_right_comm (2^d) 4272 L.length] at u
  omega

theorem absorb (cov : Double L) (n : Two L A C) (five : size A = 5)
    (guard : Guard L A B)
    (paid : 1024*census 1 1 (penalty L A B w) + 2048 * pool A (toll L A C r) ≤
      6600 * 4^d + 2048 * pool A (pocket L A C r)) : 2^d ≤ L.length := by
  have := tariff cov n five guard r
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

theorem settle (cov : Double L) (n : Two L A C) (five : size A = 5)
    (guard : Guard L A B)
    (paid : census 1 1 (penalty L A B w) + 2 * pool A (toll L A C r) ≤
      2 * pool A (pocket L A C r)) :
    182547 * 2^d ≤ 182272 * L.length ∧
    ∀ U, (∀ x, U x ≤ 1) → subtotal U (count L) ≤ subtotal U (fun _ => 1) →
      182272 * (subtotal U (fun _ => 1) - subtotal U (count L)) + 275 * 4^d ≤
        182272 * (subtotal (outside U) (count L) - subtotal (outside U) (fun _ => 1)) := by
  have t := tariff cov n five guard r
  have h : 182547 * 4^d ≤ 182272 * (2^d * L.length) := by omega
  constructor
  · rw [show 4^d = 2^d * 2^d by rw [←Nat.mul_pow],
        Nat.mul_left_comm 182547,Nat.mul_left_comm 182272] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.two_pow_pos _)
  intro U binary loss
  have m := partition binary (count L)
  rw [census_count] at m
  have a := partition binary (fun _ => 1)
  rw [census_const,Nat.one_mul] at a
  change _ = 4^d at a
  omega

end Ternary.Active.Refine.Cascade.Flow
