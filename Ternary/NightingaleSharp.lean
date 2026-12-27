import Ternary.NightingaleCharge

namespace Ternary.Nightingale
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {b : Box d}
open Plover Loon
open Merganser
open Zosterops (tune)
variable {U : Weight d} {K h A B F p q : Nat}

/-! Keep the entire asymptotic price after clipping at a fixed constant. -/

section
theorem slack {C z H u : Nat} (ha : 0<A) (hp : p*(B+1)<q*(12*A))
    (hc : 2*p*C≤d) (hw : 2*p*B*h≤d)
    (hs : 12*A*4^d ≤ margin B C d h*z + H*d*u) :
    p*4^d ≤ q*d*z+p*H*d*u := by
  have ht := Nat.mul_le_mul_right d (show p*(B+1)+1 ≤ q*(12*A) from hp)
  have hb : p*margin B C d h ≤ q*(12*A)*d := by
    unfold margin
    grind
  have := Nat.mul_le_mul_right z hb
  have := Nat.mul_le_mul_left p hs
  have he : 0<12*A := Nat.mul_pos (by decide) ha
  have := Nat.le_mul_of_pos_left (p*H*d*u) he
  apply Nat.le_of_mul_le_mul_left _ he
  grind

theorem discount {t H u z : Nat} (hd : 0<d) (ht : 0<t) (hH : 0<H)
    (hw : H*t*d^3 ≤ h^4) (hu : h^4*u ≤ t*d^2*4^d)
    (hs : (132*p+1)*4^d ≤ (132*q)*d*z+H*d*u) :
    p*4^d ≤ q*d*z := by
  have hz : H*d*u ≤ 4^d := by
    have hp : 0<h^4 := Nat.lt_of_lt_of_le
      (Nat.mul_pos (show 0<H*t from Nat.mul_pos hH ht) (Nat.pow_pos hd)) hw
    have := Nat.mul_le_mul_left (H*d) hu
    have := Nat.mul_le_mul_right (4^d) hw
    apply Nat.le_of_mul_le_mul_left _ hp
    grind
  grind

/-- All the credited windows have a typical number of stars, and
*every* mark there has rank near half the dimension. -/
theorem localized (hp : p*131<q*3186) (c : Nat) :
    ∃ D J R K : Nat, ∀ {n w : Nat} {X : List (Box n)},
      D≤n → J*n^3≤w^4 → R*w≤n → Double X → X.length ≤ c*2^n →
      p*4^n ≤ q*n*census 1 1 (clipped (blur w X) K X) := by
  let x := 132*p+1
  let a := 110*x+1
  let H := extra (alpha a) (tune (gamma a))
  let C := flat (alpha a) (tune (gamma a))
  have hp' : x*131 < (132*q)*3186 := by unfold x; omega
  have ht : x*(beta a+1)<(132*q)*(12*alpha a) := Kiskadee.tune_for hp'
  refine ⟨2*x*C+1,(x*H+1)*(729+162*c),2*x*beta a,H,?_⟩
  intro n w X hd hw hr cov hm
  have hn : 0<n := by omega
  have hb := capped cov (use_rate cov (show 1≤a by unfold a; omega)) (gamma_pos a)
    hn (Nat.le_refl H) (narrow w X)
  have hs := slack (alpha_pos a) ht (show 2*x*C≤n by omega) hr hb
  apply discount hn (by omega) (by omega) hw (bounded_tail w hm)
  have := Nat.mul_le_mul_right (n*census 1 1 (blur w X)) (Nat.le_succ (x*H))
  change x*4^n ≤ _
  grind

theorem witness (J R : Nat) :
    ∃ D : Nat, ∀ n : Nat, D≤n → ∃ w, J*n^3≤w^4 ∧ R*w≤n := by
  let S := R+1
  refine ⟨S+J*(2*S)^4,?_⟩
  intro n hn
  have hs : 0<S := by unfold S; omega
  have hd : S≤n := by omega
  refine ⟨n/S,?_,?_⟩
  · have h1 := Nat.mod_add_div n S
    have h2 := Nat.mod_lt n hs
    have h3 : S ≤ S*(n/S) :=
      Nat.le_mul_of_pos_right _ (Nat.div_pos hd hs)
    have hz : n ≤ (2*S)*(n/S) := by rw [Nat.mul_assoc]; omega
    have hw := Nat.pow_le_pow_left hz 4
    rw [Nat.mul_pow] at hw
    have ht := Nat.mul_le_mul_right (n^3) (show J*(2*S)^4≤n by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0<(2*S)^4 from Nat.pow_pos (by omega))
    grind
  · have : R≤S := Nat.le_succ _
    exact Nat.le_trans (Nat.mul_le_mul_right _ this) (Nat.mul_div_le n S)

theorem critical (hp : p*131<q*3186) (c : Nat) :
    ∃ D K : Nat, ∀ {n : Nat} {X : List (Box n)},
      D≤n → Double X → X.length ≤ c*2^n →
      p*4^n ≤ q*n*census 1 1 (fun v => min K (countAt X v)) := by
  obtain ⟨D,J,R,K,hh⟩ := localized hp c
  obtain ⟨E,he⟩ := witness J R
  refine ⟨D+E,K,?_⟩
  intro n X hn cov hm
  obtain ⟨w,hw,hr⟩ := he n (by omega)
  apply Nat.le_trans (hh (by omega) hw hr cov hm)
  apply Nat.mul_le_mul_left
  apply census_mono
  intro v
  unfold clipped
  split <;> omega
end

end Ternary.Nightingale
