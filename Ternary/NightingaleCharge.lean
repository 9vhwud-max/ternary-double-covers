import Ternary.MerganserStrip

namespace Ternary.Nightingale
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {b : Box d}
open Plover Loon
open Merganser
open Zosterops (tune)
variable {U : Weight d} {K h A B F p q : Nat}

/-! A capped price, preserving a full register only at light windows. -/

section
/-- Clip, rather than discard, the mass of each non-erased window. -/
def clipped (U : Weight d) (K : Nat) (L : List (Box d)) (v : Window d) :=
  if U v = 0 then min K (countAt L v) else 0
def excess (U : Weight d) (K : Nat) (L : List (Box d)) (v : Window d) :=
  if U v = 0 ∧ K < countAt L v then 1 else 0
def missing (U : Weight d) (K : Nat) (L : List (Box d)) (v : Window d) :=
  U v + excess U K L v
def book (U : Weight d) (K : Nat) (L : List (Box d)) (v : Window d) :=
  if missing U K L v = 0 then units L v else []

theorem full_price (U : Weight d) (K : Nat) (L : List (Box d)) :
    Pays L (book U K L) (missing U K L) := by
  constructor
  · intro v hv
    unfold Loon.mass book
    rw [ite_eq_left hv]
    exact Nat.le_refl _
  · intro I v hv
    unfold Loon.price book
    rw [ite_eq_left hv]
    exact Nat.le_refl _

theorem cap_exact (U : Weight d) (K : Nat) (L : List (Box d)) (v : Window d) :
    Loon.mass (book U K L) v + K*excess U K L v = clipped U K L v := by
  by_cases hv : U v = 0
  · by_cases hk : K < countAt L v
    · simp [Loon.mass,book,missing,excess,clipped,hv,hk,Nat.min_eq_left (Nat.le_of_lt hk)]
    · simp [Loon.mass,book,missing,excess,clipped,hv,hk,Nat.min_eq_right (Nat.le_of_not_lt hk)]
      <;> rfl
  simp [Loon.mass,book,missing,excess,clipped,hv]

theorem cap_sum (U : Weight d) (K : Nat) (L : List (Box d)) :
    census 1 1 (Loon.mass (book U K L)) + K*census 1 1 (excess U K L) =
      census 1 1 (clipped U K L) := by
  rw [←census_mul,←census_add]
  exact congrArg (census 1 1) (funext (cap_exact U K L))

def Ranks (U : Weight d) (L : List (Box d)) (h : Nat) :=
  ∀ v, U v=0 → ∀ b ∈ units L v, 2*pairs b ≤ d+h

theorem depth_sum (hs : Ranks U L h) (K : Nat) :
    2*census 1 1 (depth (book U K L)) ≤ (d+h)*census 1 1 (Loon.mass (book U K L)) := by
  rw [←census_mul,←census_mul]
  apply census_mono
  intro v
  unfold depth Loon.mass
  rw [←total_scale,←total_const]
  apply total_le
  intro b hb
  unfold book at hb
  split at hb
  · next he =>
    unfold missing at he
    exact hs v (by omega) b hb
  · contradiction
end

/-! The full charge for windows exceeding the cap. -/

section
def margin (B C d h : Nat) := (B+1)*d+B*h+C

theorem promote {C H u x y z r : Nat}
    (hk : H≤K) (ht : 2*r ≤ (d+h)*x) (hz : x+K*y=z)
    (hs : 12*A*4^d ≤ 2*B*r + (d+C)*x + H*d*(u+y)) :
    12*A*4^d ≤ margin B C d h*z + H*d*u := by
  have hk' : H*d≤margin B C d h*K := by
    apply Nat.le_trans (Nat.mul_le_mul_right d hk)
    rw [Nat.mul_comm K]
    apply Nat.mul_le_mul_right
    unfold margin
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have := Nat.mul_le_mul_left B ht
  have := Nat.mul_le_mul_right y hk'
  rw [←hz]
  unfold margin at *
  grind

/-- Values over the cap pay for erasing their own windows.
The other erasures are still charged separately. -/
theorem capped (cov : Double L) (pr : PanelRate L A B F) (hf : 0<F)
    (hd : 0<d) (hk : extra A (tune F)≤K) (hs : Ranks U L h) :
    12*A*4^d ≤ margin B (flat A (tune F)) d h*census 1 1 (clipped U K L) +
      extra A (tune F)*d*census 1 1 U := by
  have ht := unweighted cov pr (full_price U K L) hf hd
  unfold missing at ht
  rw [census_add] at ht
  exact promote hk (depth_sum hs K) (cap_sum U K L) ht

theorem narrow (h : Nat) (L : List (Box d)) : Ranks (blur h L) L h := by
  intro v hv b hb
  have := (sharp hv).2 b hb
  unfold gap at this
  omega
end

end Ternary.Nightingale
