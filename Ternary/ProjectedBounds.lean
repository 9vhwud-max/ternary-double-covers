import Ternary.StepFurther

/-! Joint projected prices. Rather than converting each intermediate
test to a bound on size, keep the whole coefficient function. Start
with the size bound at rank seven and mix in nonlinear layer prices
at selected higher ranks. Round just once, at the target rank. -/
namespace Ternary
namespace Projected
open Lower Chart

private structure Row (n : Nat) where
  price : Nat → Nat
  rhs : Nat
  valid : ∀ L : List (Box n), Double L → rhs ≤ total L (fun b => price (pairs b))

private def start (a : Nat) : Row 7 where
  price := fun _ => a
  rhs := a * 141
  valid L h := by
    rw [total_const]
    exact Nat.mul_le_mul_left a (step_seven h)

private def up {n : Nat} (r : Row n) : Row (n+1) where
  price := fun k => (n+1-k)*r.price k + 2*k*r.price (k-1)
  rhs := 3*(n+1)*r.rhs
  valid := lift_cost r.price r.rhs r.valid

private def add {n : Nat} (r : Row n) (F : List Nat) : Row n where
  price := fun k => r.price k + Step.budget n (coeff F) k
  rhs := r.rhs + allWeight n (fun t => 50400*coeff F t) 0
  valid L h := by
    rw [total_plus]
    exact Nat.add_le_add (r.valid L h) (Step.layer (coeff F) h)

private theorem finish {n target : Nat} (r : Row n) (a cap : Nat)
    (hc : ∀ k : Fin (n+1), r.price k.val ≤ cap + a*2^k.val)
    (hs : (target-1)*cap + a*(2*3^n) < r.rhs)
    {L : List (Box n)} (h : Double L) : target ≤ L.length := by
  have hh := total_le L (fun b => r.price (pairs b))
    (fun b => cap + a*2^pairs b) (fun b _ => hc ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩)
  rw [total_plus, total_const, total_scale, volume h] at hh
  have he := Nat.lt_of_lt_of_le hs (Nat.le_trans (r.valid L h) hh)
  apply Nat.le_of_not_lt
  intro hn
  apply Nat.not_le_of_lt he
  rw [Nat.mul_comm cap]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

private def eleven : Row 11 :=
  let nine := add (up (up (start 1008000000))) [0,0,0,0,0,0,0,0,217000,4525381]
  add (up (up nine)) [0,0,0,0,560000,353500,1187550,715075]

private def twelve : Row 12 :=
  let ten := add (up (up (up (start 87091200000)))) [0,0,0,0,0,0,0,0,0,257731352]
  let r := add (up ten) [0,0,0,0,64512000,0,0,0,0,0,5331544413]
  add (up r) [0,0,0,0,0,292812800,945264320,720121696,1302102128]

private def thirteen : Row 13 :=
  let r := add (up (up (up (up (start 20820240000000)))))
    [0,0,0,0,19663560000,0,0,0,0,0,458909663020]
  let s := add (up r) [0,0,0,0,0,90118224000]
  add (up s) [0,0,0,0,0,0,2411633817600,1410111629640,4487873587932,2105416277814,
    0,57068260344403]

end Projected
open Projected

set_option maxHeartbeats 6000000 in
theorem projected_eleven {L : List (Box 11)} (h : Double L) : 1724 ≤ L.length :=
  finish eleven 38556000000 65028096000000 (by decide +kernel) (by decide +kernel) h

set_option maxHeartbeats 6000000 in
theorem projected_twelve {L : List (Box 12)} (h : Double L) : 3261 ≤ L.length :=
  finish twelve 44089920000000 119391584256000000 (by decide +kernel) (by decide +kernel) h

set_option maxHeartbeats 6000000 in
theorem projected_thirteen {L : List (Box 13)} (h : Double L) : 6185 ≤ L.length :=
  finish thirteen 146860767900000000 664861884825600000000 (by decide +kernel) (by decide +kernel) h

end Ternary
