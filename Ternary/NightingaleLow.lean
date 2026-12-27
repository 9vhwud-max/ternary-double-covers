import Ternary.NightingaleSharp

namespace Ternary.Nightingale
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {b : Box d}
open Plover Loon
open Merganser
open Zosterops (tune)
variable {U : Weight d} {K h A B F p q : Nat}

/-! Bounded normalized cost allows complete removal of large multiplicities. -/

section
def light (U : Weight d) (T : Nat) (L : List (Box d)) (v : Window d) :=
  if U v = 0 ∧ countAt L v ≤ T then countAt L v else 0

theorem throw_out (U : Weight d) (K T : Nat) (L : List (Box d)) :
    T*census 1 1 (clipped U K L) ≤
      T*census 1 1 (light U T L) + K*(2^d*L.length) := by
  rw [←Heron.pure_count,←census_mul,←census_mul,←census_mul,←census_add]
  apply census_mono
  intro v
  by_cases hv : U v = 0
  · simp only [clipped,light,hv,ite_true,true_and]
    split
    · have := Nat.mul_le_mul_left T (Nat.min_le_right K (countAt L v))
      omega
    · next hn =>
      rw [Nat.mul_zero,Nat.zero_add,Nat.mul_comm T]
      exact Nat.mul_le_mul (Nat.min_le_left _ _) (by omega)
  · simp [clipped,hv]

theorem budget {z u c m T : Nat} (ht : 0<T) (hk : 132*q*K*c ≤ T)
    (hm : d*m ≤ c*2^d) (hs : (132*p+1)*4^d ≤ 132*q*d*z)
    (hu : T*z ≤ T*u+K*(2^d*m)) :
    p*4^d ≤ q*d*u := by
  have := Nat.mul_le_mul_left (132*q*K*2^d) hm
  have := Nat.mul_le_mul_right (4^d) hk
  have := Nat.mul_le_mul_left (132*q*d) hu
  have := Nat.mul_le_mul_left T hs
  apply Nat.le_of_mul_le_mul_left _ ht
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at *
  grind

theorem cut (hp : p*131<q*3186) (c : Nat) :
    ∃ D J R T : Nat, ∀ {n w : Nat} {X : List (Box n)},
      D≤n → J*n^3≤w^4 → R*w≤n → Double X → n*X.length ≤ c*2^n →
      p*4^n ≤ q*n*census 1 1 (light (blur w X) T X) := by
  obtain ⟨D,J,R,K,hh⟩ := localized (show (132*p+1)*131 < (132*q)*3186 by omega) c
  let T := 132*q*K*c+1
  refine ⟨D+1,J,R,T,?_⟩
  intro n w X hn hw hr cov hm
  have he := Nat.le_trans (Nat.le_mul_of_pos_left X.length (show 0<n by omega)) hm
  exact budget (show 0<T by unfold T; omega) (Nat.le_succ _) hm (hh (by omega) hw hr cov he)
    (throw_out _ K T X)

theorem low_only (hp : p*131<q*3186) (c : Nat) :
    ∃ D T : Nat, ∀ {n : Nat} {X : List (Box n)},
      D≤n → Double X → n*X.length ≤ c*2^n →
      p*4^n ≤ q*n*census 1 1 (fun v => if countAt X v ≤ T then countAt X v else 0) := by
  obtain ⟨D,J,R,T,hh⟩ := cut hp c
  obtain ⟨E,he⟩ := witness J R
  refine ⟨D+E,T,?_⟩
  intro n X hn cov hm
  obtain ⟨w,hw,hr⟩ := he n (by omega)
  apply Nat.le_trans (hh (by omega) hw hr cov hm)
  apply Nat.mul_le_mul_left
  apply census_mono
  intro v
  unfold light
  split <;> split <;> omega
end

end Ternary.Nightingale
