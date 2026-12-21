import Ternary.BeaconSparsePack

/-! How many paid eight-entry rectangle-free masks are possible when
    even a 5% trigger gain does not suffice on its own? -/
namespace Ternary.BeaconSparse
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
open AuroraDense
set_option maxHeartbeats 2000000
variable {n : Nat} {j k : Fin n} {L : List (Box (n+1))} {i : Fin (n+1)}

variable (L i j k)
variable (g : Fin (n+1) → Window (n+1) → Nat)

noncomputable def octet (q : Window n → Nat) (y : Window n) :=
  if face j k q y = 8 ∧ Torn j k q y then 1 else 0

noncomputable def pressure (y : Window n) :=
  let a := face j k (fun x => bestTwo (reserveAt L i g x)) y
  let b := face j k (fun x => sum3 (reserveAt L i g x)) y
  if b=0 then 2 else if a=0 then 1 else 0

noncomputable def paidCycles (y : Window n) :=
  pressure j k L i g y * sum3 (fun a => octet j k (prescribed L i a) y)

theorem octet_bound (q : Window n → Nat) (y : Window n) :
    4*octet j k q y ≤ quota j k q y - face j k q y := by
  unfold octet;split
  · rename_i e
    rw [quota,ite_eq_left e.2,e.1];decide
  exact Nat.zero_le _

theorem paid_bound (y : Window n) :
    164*paidCycles j k L i g y ≤ bonus j k L i g y := by
  have u (a) := octet_bound j k (prescribed L i a) y
  have z : 4*sum3 (fun a => octet j k (prescribed L i a) y) ≤ extra L i j k y := by
    have := u 0;have := u 1;have := u 2
    simp only [sum3,extra];omega
  unfold paidCycles pressure bonus
  dsimp only
  split <;> (repeat' split) <;> omega

private theorem seen_price (v s : Nat) : 114*s ≤ price v s := by unfold price;omega

theorem seen_base :
    114*census 1 1 (Prism.seen g) ≤ census 1 1 (base L i g) := by
  rw [←census_mul,←extend_sum (fun x => 114*Prism.seen g x) i]
  apply census_mono
  intro y
  unfold base sum4 sum3 used
  exact Nat.add_le_add (seen_price _ _)
    (Nat.add_le_add (Nat.add_le_add (seen_price _ _) (seen_price _ _)) (seen_price _ _))

variable {L g j k}

theorem cycle_test (h : Double L) (w : Five L) (p : j ≠ k)
    (ok : ∀ a x, g a x ≤ Prism.source L a x)
    (u : 24*4^(n+1) + 456*Prism.chosen g ≤
      456*census 1 1 (Prism.seen g) + 41*census 1 1 (paidCycles j k L i g)) :
    2^(n+1) < L.length := by
  have z := census_mono 1 1 (paid_bound j k L i g)
  rw [census_mul] at z
  have := seen_base L i g
  exact settle i h w p ok (by omega)

theorem near (h : Double L) (w : Five L) (p : j ≠ k)
    (ok : ∀ a x, g a x ≤ Prism.source L a x)
    (u : 4^(n+1) + 20*Prism.chosen g ≤ 20*census 1 1 (Prism.seen g))
    (v : 6*4^(n+1) ≤ 205*census 1 1 (paidCycles j k L i g)) :
    2^(n+1) < L.length :=
  cycle_test i h w p ok (by omega)

end Ternary.BeaconSparse
