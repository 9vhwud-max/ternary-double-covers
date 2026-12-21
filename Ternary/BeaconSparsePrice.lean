import Ternary.BeaconSparse

/-! Refundable ordinary-window prices. Two different ordinary letters
    catch each excess hidden mark at least once, all three exactly twice. -/
namespace Ternary.BeaconSparse
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
open AuroraDense
set_option maxHeartbeats 2000000
variable {n : Nat} {j k : Fin n} {L : List (Box (n+1))} {i : Fin (n+1)}

def price (u s : Nat) := 114 * max (if 4 ≤ u then 1 else 0) s + 41*(u-4)

def allowance (u s : Nat) :=
  if s = 0 then (if u < 2 then 41*(2-u) else 0) else 41*(4-u)

theorem pricing {u z s : Nat} (le : u ≤ z) (ev : z%2=0) :
    price u s ≤ price z s ∧
    price u s + 41*z ≤ price z s + 41*u + allowance u s := by
  unfold price allowance
  by_cases a : s = 0
  · subst s;simp only [Nat.max_eq_left (Nat.zero_le _),ite_true]
    (repeat' split) <;> omega
  have b (t : Nat) : max (if 4 ≤ t then 1 else 0) s = s := by
    split <;> omega
  rw [b,b,ite_eq_right a];omega

def bestTwo (h : Fin 3 → Nat) := min (h 1 + h 2) (min (h 0 + h 2) (h 0 + h 1))

private theorem combine (u z q b s : Fin 3 → Nat) (le : ∀ a, q a ≤ b a)
    (ev : ∀ a, z a%2=0)
    (gap : ∀ a, u a + sum3 b + q a = z a + sum3 q + b a) :
    let cost := fun a => allowance (u a) (s a)
    let c := sum3 fun a => price (u a) (s a)
    let t := sum3 fun a => price (z a) (s a)
    c ≤ t ∧
    c + 41 * sum3 b ≤ t + 41 * sum3 q + bestTwo cost ∧
    c + 82 * sum3 b ≤ t + 82 * sum3 q + sum3 cost := by
  have g0 := gap 0;have g1 := gap 1;have g2 := gap 2
  have := le 0;have := le 1;have := le 2
  simp only [sum3] at g0 g1 g2
  have := pricing (s:=s 0) (u:=u 0) (by omega) (ev 0)
  have := pricing (s:=s 1) (u:=u 1) (by omega) (ev 1)
  have := pricing (s:=s 2) (u:=u 2) (by omega) (ev 2)
  simp only [sum3,bestTwo];omega

variable (L) (i) (g : Fin (n+1) → Window (n+1) → Nat)

def ordinary (y : Window n) (a : Fin 3) :=
  count (bin L i (.one a)) y + (AuroraDense.score L i y - prescribed L i a y)

noncomputable def used (y : Window n) (a : Fin 3) :=
  Prism.seen g (extendAt y i (some a))

noncomputable def reserveAt (y : Window n) (a : Fin 3) :=
  allowance (ordinary L i y a) (used i g y a)

noncomputable def base (y : Window n) :=
  price (count (oddSlice L i none) y) (Prism.seen g (extendAt y i none)) +
  sum3 fun a => price (ordinary L i y a) (used i g y a)

noncomputable def gross (x : Window (n+1)) :=
  price (count L x) (Prism.seen g x)

noncomputable def actual (y : Window n) :=
  sum4 fun u => gross L g (extendAt y i u)

variable {L i}
theorem local_credit (h : Double L) (i : Fin (n+1)) (y : Window n) :
    base L i g y ≤ actual L i g y ∧
    base L i g y + 41*hidden L i y ≤
      actual L i g y + 41*AuroraDense.score L i y + bestTwo (reserveAt L i g y) ∧
    base L i g y + 82*hidden L i y ≤
      actual L i g y + 82*AuroraDense.score L i y + sum3 (reserveAt L i g y) := by
  let z := fun a => count (restrictList L i a) y
  let q := fun a => prescribed L i a y
  let b := fun a => count (bin L i (.omitOne a)) y
  have le (a) : q a ≤ b a := by unfold q b;rw [←invisible h];omega
  have ev (a) : z a % 2 = 0 := by
    have p : z a % 4 + 2*carry (restrictList L i a) y = 2 :=
      carry_formula (restrict_double h i a) _
    omega
  have gap (a) : ordinary L i y a + sum3 b + q a = z a + sum3 q + b a := by
    have p : count (bin L i (.one a)) y + sum3 b = z a + b a := colour L i a y
    have t : q a ≤ sum3 q := by
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> unfold sum3 <;> omega
    change count (bin L i (.one a)) y + (sum3 q - q a) + _ + _ = _
    omega
  have e (a) : count L (extendAt y i (some a)) = z a := (oddSlice_count _ _ _ _).symm
  have d := combine (ordinary L i y) z q b (used i g y) le ev gap
  unfold actual base
  simp only [sum4,gross,e,oddSlice_count]
  unfold reserveAt hidden AuroraDense.score used
  unfold q b used at d
  omega

theorem extend_sum (f : Window (n+1) → Nat) (i : Fin (n+1)) :
    census 1 1 (fun y => sum4 fun u => f (extendAt y i u)) = census 1 1 f := by
  induction n with
  | zero => simp [sum4,sum3,extendAt,census]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      conv => rhs; rw [census]
      simp only [Nat.one_mul];rfl
    | succ i =>
      rw [census,census]
      simp only [Nat.one_mul,census_add]
      have e (a : Cut) :
          census 1 1 (fun y : Window n => sum4 fun u => f (extendAt (a,y) i.succ u)) =
            census 1 1 (fun y => f (a,y)) := ih (fun y => f (a,y)) i
      simp only [e]

end Ternary.BeaconSparse
