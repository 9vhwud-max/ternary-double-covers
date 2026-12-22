import Ternary.HaloTilt

/-! The pair-overlap consequence of geometric tilting. -/
namespace Ternary.HaloTilt
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip
set_option maxHeartbeats 2800000
variable {d : Nat} {A M : List (Box (d+3))}

private theorem square (u v : Nat) : 2*u*v ≤ u*u+v*v := by
  rcases Nat.le_total u v with h|h
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h;grind

theorem cauchy (f g : Window d → Nat)
    (p : 0 < census 1 1 (fun x => g x * g x)) :
    census 1 1 (fun x => f x*g x)*census 1 1 (fun x => f x*g x) ≤
      census 1 1 (fun x => f x*f x)*census 1 1 (fun x => g x*g x) := by
  let u := census 1 1 (fun x => f x*g x)
  let v := census 1 1 (fun x => g x*g x)
  have a (x : Window d) : (2*u*v)*(f x*g x) ≤
      (v*v)*(f x*f x)+(u*u)*(g x*g x) := by
    have := square (v*f x) (u*g x)
    grind
  have b := census_mono 1 1 a
  rw [census_mul,census_add,census_mul,census_mul] at b
  apply Nat.le_of_mul_le_mul_left _ p
  unfold u v at b;grind

theorem heavy (lo : Floor (d+2)) (h : Mixed A M)
    {a b c : Nat} (le : b ≤ a) (pos : 0 < a) (u : c ≤ d)
    (cost : (d-c)*(A.length+M.length) ≤ 6*d*2^d) :
    weight a b d c*(2^d*(A.length+M.length)) ≤
      census 1 1 (fun x => qty A M x * weight a b d (stars x)) := by
  have m : census 1 1 (fun x => stars x * qty A M x) ≤ c*(2^d*(A.length+M.length)) := by
    have e := faceBound lo h
    rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at e
    have := Nat.mul_le_mul_left (2^d) cost
    have := congrArg (fun t => t*2^d*(A.length+M.length)) (Nat.sub_add_cancel u)
    grind
  have t (x : Window d) :
      ((a+c*(a-b))*weight a b d c)*qty A M x ≤
      a*(qty A M x*weight a b d (stars x)) +
        ((a-b)*weight a b d c)*(stars x*qty A M x) := by
    have := Nat.mul_le_mul_right (qty A M x) (tangent a b d c _ le pos u (stars_le x))
    grind
  have z := census_mono 1 1 t
  rw [census_mul,quantity,census_add,census_mul,census_mul] at z
  have := Nat.mul_le_mul_left ((a-b)*weight a b d c) m
  apply Nat.le_of_mul_le_mul_left _ pos
  grind

theorem geometric (lo : Floor (d+2)) (h : Mixed A M)
    {a b c : Nat} (le : b ≤ a) (pos : 0 < a) (u : c ≤ d)
    (cost : (d-c)*(A.length+M.length) ≤ 6*d*2^d) :
    (A.length+M.length)^2*(4^d*(weight a b d c)^2) ≤
      overlapMass A M*(3*a*a+b*b)^d := by
  have e := heavy lo h le pos u cost
  have q := cauchy (qty A M) (fun x => weight a b d (stars x)) (by
    rw [squares]
    exact Nat.pow_pos (Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by decide) pos) pos) _))
  rw [doubleCount,squares] at q
  have := Nat.le_trans (Nat.mul_le_mul e e) q
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]]
  rw [Nat.pow_two,Nat.pow_two]
  grind

end Ternary.HaloTilt
