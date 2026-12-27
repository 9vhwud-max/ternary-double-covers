import Ternary.RedpollJoint

namespace Ternary.Redpoll
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d : Nat} {L : List (Box d)} {v : Window d} {U Z : Weight d}
open Loon Parula Merganser
variable {p q h c : Nat}

/-! Choose a nonvacuous square-root width independently of the cover. -/

section
open Nightingale

theorem ceiling (m : Nat) : ∃ a : Nat, a^2≤m ∧ m<(a+1)^2 := by
  induction m with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ m ih =>
    obtain ⟨a,ha,hb⟩ := ih
    by_cases h : m+1<(a+1)^2
    · exact ⟨a,by omega,h⟩
    · refine ⟨a+1,by omega,?_⟩
      have : (a+1)^2 < (a+1+1)^2 := by grind
      omega

theorem witness (K R n : Nat) (hn : 1+196*R^2*(K+1)≤n) :
    ∃ w : Nat, K*n^2≤w^4 ∧ R*(3*w+4)≤n ∧ w^2≤4*(K+1)*n := by
  obtain ⟨a,ha,hb⟩ := ceiling ((K+1)*n)
  have hp : (a+1)^2≤4*(K+1)*n := by
    by_cases hz : a=0
    · subst a
      have : n≤(K+1)*n := Nat.le_mul_of_pos_left _ (by omega)
      grind
    · obtain ⟨b,hx⟩ := Nat.exists_eq_add_of_le (show 1≤a by omega)
      rw [hx] at ha ⊢
      grind
  refine ⟨a+1,?_,?_,hp⟩
  · have := Nat.pow_le_pow_left (Nat.le_of_lt hb) 2
    have := Nat.mul_le_mul_right (n^2) (show K≤(K+1)^2 by grind)
    grind
  · apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    have ht := Nat.pow_le_pow_left (show 3*(a+1)+4≤7*(a+1) by omega) 2
    have := Nat.mul_le_mul_left (R^2) ht
    have := Nat.mul_le_mul_left (49*R^2) hp
    have := Nat.mul_le_mul_right n (show 196*R^2*(K+1)≤n by omega)
    grind

/-- An integer square-root formulation: the cutoff w^2 is at
most a constant times n; both constants are uniform in the cover. -/
theorem root_scale (hp : p*131<q*3186) (c : Nat) :
    ∃ D F T : Nat, ∀ n : Nat, D≤n → ∃ w : Nat, w^2≤F*n ∧
      ∀ X : List (Box n), Double X → n*X.length≤c*2^n →
        p*4^n ≤ q*n*census 1 1 (light (blur (3*w+4) X) T X) := by
  obtain ⟨D,K,R,T,ht⟩ := gaussian hp c
  refine ⟨D+1+196*R^2*(K+1),4*(K+1),T,?_⟩
  intro n hn
  obtain ⟨w,hw,hr,hf⟩ := witness K R n (by omega)
  exact ⟨w,hf,fun X cov hm => ht (by omega) hw hr cov hm⟩
end

end Ternary.Redpoll
