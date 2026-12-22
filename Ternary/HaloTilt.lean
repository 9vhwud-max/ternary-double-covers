import Ternary.HaloClip

/-! A geometric tilt: the star mean of the marked windows forces
exponential, not just linear, growth in their second moment. -/
namespace Ternary.HaloTilt
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip
set_option maxHeartbeats 3200000

def weight (a b d s : Nat) := a^(d-s)*b^s

private theorem step (a b d s : Nat) (le : s < d) :
    weight a b d (s+1)*a = weight a b d s*b := by
  unfold weight
  rw [Nat.pow_succ,show d-s = (d-(s+1))+1 by omega,Nat.pow_succ a]
  ac_rfl

private theorem left (a b d c s : Nat) (p : b ≤ a) (v : c ≤ d) (u : s ≤ c) :
    weight a b d c ≤ weight a b d s ∧
    (a+(c-s)*(a-b))*weight a b d c ≤ a*weight a b d s := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.add_succ] at v ⊢
    generalize h : s+k = c at ih v ⊢
    have e : s ≤ c := by omega
    obtain ⟨l,r⟩ := ih (by omega) e
    have w := step a b d c v
    have le : weight a b d (c+1) ≤ weight a b d c := by
      by_cases q : a = 0
      · have b0 : b=0 := by omega
        simp [weight,b0]
      apply Nat.le_of_mul_le_mul_right _ (show 0<a by omega)
      rw [w];exact Nat.mul_le_mul_left _ p
    refine ⟨Nat.le_trans le l,?_⟩
    have k := Nat.mul_le_mul_left ((c-s)*(a-b)) le
    have h := Nat.mul_le_mul_left (a-b) le
    have z := congrArg (fun t => t*weight a b d c) (Nat.sub_add_cancel p)
    have q := congrArg (fun t => t*(a-b)*weight a b d (c+1)) (show c+1-s=c-s+1 by omega)
    grind

private theorem right (a b d c s : Nat) (p : b ≤ a) (v : s ≤ d) (u : c ≤ s) (pos : 0<a) :
    weight a b d s ≤ weight a b d c ∧
    a*weight a b d c ≤ a*weight a b d s + (s-c)*(a-b)*weight a b d c := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le u
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Nat.add_succ] at v ⊢
    generalize h : c+k = s at ih v ⊢
    have e : c ≤ s := by omega
    obtain ⟨l,r⟩ := ih (by omega) e
    have w := step a b d s v
    have le : weight a b d (s+1) ≤ weight a b d s := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [w];exact Nat.mul_le_mul_left _ p
    refine ⟨Nat.le_trans le l,?_⟩
    have k := Nat.mul_le_mul_left (a-b) l
    have z := congrArg (fun t => t*weight a b d s) (Nat.sub_add_cancel p)
    have q := congrArg (fun t => t*(a-b)*weight a b d c) (show s+1-c=s-c+1 by omega)
    grind

theorem tangent (a b d c s : Nat) (p : b ≤ a) (pos : 0 < a) (v : c ≤ d) (u : s ≤ d) :
    (a+c*(a-b))*weight a b d c ≤ a*weight a b d s + s*(a-b)*weight a b d c := by
  rcases Nat.le_total s c with r|r
  · have := (left a b d c s p v r).2
    have := congrArg (fun t => t*(a-b)*weight a b d c) (Nat.sub_add_cancel r)
    grind
  have := (right a b d c s p u r pos).2
  have := congrArg (fun t => t*(a-b)*weight a b d c) (Nat.sub_add_cancel r)
  grind

theorem squares (a b d : Nat) :
    census 1 1 (fun x : Window d => weight a b d (stars x)*weight a b d (stars x)) =
      (3*a*a+b*b)^d := by
  induction d with
  | zero => simp [weight,census,stars]
  | succ d ih =>
    have l (x : Window d) :
        weight a b (d+1) (stars x+1) = b*weight a b d (stars x) := by
      unfold weight;rw [Nat.succ_sub_succ,Nat.pow_succ];ac_rfl
    have r (x : Window d) :
        weight a b (d+1) (stars x) = a*weight a b d (stars x) := by
      unfold weight;rw [show d+1-stars x=d-stars x+1 by have := stars_le x;omega,Nat.pow_succ];ac_rfl
    have t (j m : Nat) : j*m*(j*m)= j*j*(m*m) := by ac_rfl
    rw [census,Nat.pow_succ]
    simp only [stars,ite_true,reduceCtorEq,ite_false,Nat.one_mul,l,r,t b,t a,census_add,census_mul,ih]
    grind

end Ternary.HaloTilt
