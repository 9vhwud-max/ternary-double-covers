import Ternary.DotterelSupply

namespace Ternary.Dotterel
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {α β γ : Type} {d n m r q k : Nat}
open Plover Heron Brant Cormorant

/-! All fixed caps give polynomial gains, and a near-linear price requires every fixed tail. -/

section
section
variable {L : List (Box d)} {M W H u a : Nat}

theorem small_tail (hm : 0<M) (e : d*M*W^n ≤ (2*d*M)^n*budgetAt k d M H)
    (h : d*H≤u*M) : d*W^n ≤ (2*d*M)^n*(fee k+4^k*u) := by
  have b : budgetAt k d M H≤(fee k+4^k*u)*M := by
    unfold budgetAt
    rw [Nat.add_mul,Nat.mul_assoc (4^k)]
    exact Nat.add_le_add (Nat.le_refl _) (Nat.mul_le_mul_left _ h)
  apply Nat.le_of_mul_le_mul_left _ hm
  exact calc
    _ = d*M*W^n := by ac_rfl
    _ ≤ _ := e
    _ ≤ (2*d*M)^n*((fee k+4^k*u)*M) := Nat.mul_le_mul_left _ b
    _ = _ := by ac_rfl

/-- For each fixed threshold, a polynomial improvement under a sparse upper tail. -/
theorem polynomial (h : Double L) (hd : 0<d) (hr : 0<r) (big : breadth r ≤ q)
    (hs : d*tailCount L r ≤ u*mass L) :
    d*(2^d)^(power r q) ≤ (2*d*L.length)^(power r q)*(fee (q*r)+4^(q*r)*u) := by
  have e := small_tail (mass_positive h hd) (tradeoff h hd hr big) hs
  have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
  have hm : mass L=2^d*L.length := pure_count L
  rw [h4,hm,Nat.mul_pow,show 2*d*(2^d*L.length)=2^d*(2*d*L.length) by ac_rfl,
    Nat.mul_pow (2^d) (2*d*L.length)] at e
  apply Nat.le_of_mul_le_mul_left _ (show 0<(2^d)^(power r q) from
    Nat.pow_pos (Nat.pow_pos (by decide)))
  exact calc
    _ = d*((2^d)^(power r q)*(2^d)^(power r q)) := by ac_rfl
    _ ≤ _ := e
    _ = _ := by ac_rfl

theorem bounded (h : Double L) (hd : 0<d) (hr : 0<r) (big : breadth r ≤ q)
    (cap : ∀ v, countAt L v < 2^r) :
    d*(2^d)^(power r q) ≤ (2*d*L.length)^(power r q)*fee (q*r) := by
  have z : tailCount L r=0 := by
    have e (v : Window d) : high L r v=0 := no (Nat.not_le_of_lt (cap v))
    simp only [tailCount,Brant.tally,funext e,census_const,Nat.zero_mul]
  have b := polynomial h hd hr big (u:=0) (by simp [z])
  simpa using b

theorem isolate_tail (hw : 0<W) (hd : 0<d)
    (e : d*M*W^n≤(2*d*M)^n*budgetAt k d M H) (m : d*M≤a*W)
    (t : 2*(2*a)^n*fee k ≤ d) :
    M ≤ 2*(2*a)^n*4^k*H := by
  have h : 2*d*M≤2*a*W := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 m
  have g := Nat.le_trans e (Nat.mul_le_mul_right (budgetAt k d M H)
    (Nat.pow_le_pow_left h n))
  rw [Nat.mul_pow (2*a)] at g
  have c : d*M≤(2*a)^n*budgetAt k d M H := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<W^n from Nat.pow_pos hw)
    exact Nat.le_trans g (by exact Nat.le_of_eq (by ac_rfl))
  apply Nat.le_of_mul_le_mul_left _ hd
  have b := Nat.mul_le_mul_right M t
  unfold budgetAt at c
  grind

/-- Near the inverse-linear scale, the tail above every fixed threshold is macroscopic. -/
theorem unavoidable (h : Double L) (hd : 0<d) (hr : 0<r) (big : breadth r≤q)
    (price : d*L.length ≤ a*2^d) (large : 2*(2*a)^(power r q)*fee (q*r) ≤ d) :
    2^d*L.length ≤ 2*(2*a)^(power r q)*4^(q*r)*tailCount L r := by
  have hm : mass L=2^d*L.length := pure_count L
  have m : d*mass L ≤ a*4^d := by
    have e := Nat.mul_le_mul_left (2^d) price
    have h4 : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
    rw [hm,h4]
    exact calc
      _ = 2^d*(d*L.length) := by ac_rfl
      _ ≤ _ := e
      _ = _ := by ac_rfl
  rw [←hm]
  exact isolate_tail (Nat.pow_pos (by decide)) hd (tradeoff h hd hr big) m large
end
end

end Ternary.Dotterel
