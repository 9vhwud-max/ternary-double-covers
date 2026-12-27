import Ternary.OystercatcherTables

namespace Ternary.Oystercatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Projection
variable {d n a b : Nat} {L E R S : List (Box d)} {p : Query d}

/-! Resilience to a whole dictionary and both tails simultaneously. -/

section
set_option exponentiation.threshold 2048
variable {j h c x y : Nat}

theorem small_union (hr : Represents p E S) (he : E.length≤c*2^d)
    (hs : 10000^size p*c^256*S.length*j^514 ≤ 12401^size p) :
    j*census 1 1 (Loon.touch E) ≤ 4^d := by
  have ht := signatures hr
  have hu := Nat.mul_le_mul_right (j^514) ht
  have hw := Nat.mul_le_mul_left (10000^size p) (Nat.pow_le_pow_left he 256)
  have hv := Nat.mul_le_mul_right (S.length*(4^d)^514*j^514) hw
  have hb := Nat.mul_le_mul_right ((2^d)^256*(4^d)^514) hs
  apply (Nat.pow_le_pow_iff_left (n:=514) (by decide)).mp
  apply Nat.le_of_mul_le_mul_left _
    (show 0<12401^size p*(2^d)^256 from Nat.mul_pos (Nat.pow_pos (by decide))
      (Nat.pow_pos (Nat.pow_pos (by decide))))
  rw [Nat.mul_pow]
  rw [Nat.mul_pow] at hv
  exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hu
    (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hv
      (Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hb (Nat.le_of_eq (by ac_rfl)))))))

theorem combined (R E : List (Box d)) (h : Nat) :
    Loon.CoversAway (R++E) (Merganser.central h R)
      (fun v => Loon.touch E v + Merganser.blur h R v) := by
  intro v hv
  change Loon.touch E v + Merganser.blur h R v = 0 at hv
  exact (Loon.erase R E v (by omega)).trans (Merganser.unchanged h R v (by omega))

theorem rank_tail (hd : 0<d) (hm : R.length≤c*2^d)
    (hw : (j+1)*(729+162*c)*d^3≤h^4) :
    j*d*census 1 1 (Merganser.blur h R) ≤ 4^d := by
  have hp : 0<h^4 := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos hd)) hw
  apply Nat.le_of_mul_le_mul_left _ hp
  have he := Nat.mul_le_mul_left (j*d) (Merganser.bounded_tail h hm)
  have := Nat.mul_le_mul_right (4^d) hw
  have := Nat.zero_le ((729+162*c)*d^3*4^d)
  grind

/-- Discard all occurrences accounted for by a small signature
dictionary and then discard both pair-rank tails of what is left. -/
theorem residual (hp : x*131<y*3186) (c : Nat) :
    ∃ D K H : Nat, ∀ {n w : Nat} {X Y Z : List (Box n)} {p : Query n},
      D≤n → K*n^3≤w^4 → Double (X++Y) → (X++Y).length ≤ c*2^n → Represents p Y Z →
      10000^size p*c^256*Z.length*(H*n)^514 ≤ 12401^size p →
      x*2^n ≤ y*n*(Merganser.central w X).length := by
  obtain ⟨D,H,hh⟩ := Loon.eventual (show (263*x+2)*131 < (263*y)*3186 by omega)
  refine ⟨D+1,(H+1)*(729+162*c),H+1,?_⟩
  intro n w X Y Z p hd hw cov hm hr hs
  have hu := hh (show D≤n by omega) cov (combined X Y w)
  rw [census_add] at hu
  rw [List.length_append] at hm
  have hv := rank_tail (show 0<n by omega) (show X.length≤c*2^n by omega) hw
  have ht := small_union hr (show Y.length≤c*2^n by omega) hs
  have hz : H*n*census 1 1 (Loon.touch Y) ≤ 4^n :=
    Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ H))) ht
  rw [show 4^n = 2^n*2^n by rw [←Nat.mul_pow]] at hv hz hu
  apply Nat.le_of_mul_le_mul_left _ (show 0<263*2^n from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  grind
end

end Ternary.Oystercatcher
