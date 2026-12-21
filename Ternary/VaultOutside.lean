import Ternary.VaultForce
import Ternary.VaultSix

namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000

open Purse OuterPay

variable {d : Nat} {A : List (Box d)}

theorem cut (P : Window d → Prop) (f : Window d → Nat) :
    fund P f + fund (fun x => ¬P x) f = census 1 1 f := by
  unfold fund;rw [←census_add]
  apply congrArg (census 1 1);funext x;by_cases a : P x <;> simp [a]

theorem cap (P : Window d → Prop) :
    fund P (Junction.bill A) ≤ 24 * fund P (fun _ => 1) := by
  unfold fund;rw [←census_mul]
  apply census_mono;intro y
  have := max_bill A y
  by_cases p : P y <;> simp [p,this]

/-- Ordinary-sibling payments survive arbitrary changes to the invisible boxes. -/
theorem robust {B : List (Box 6)} (h : Double B) (w : Five B) (v : oddSlice B 0 none = raw)
    (same : ∀ t ∈ B, isPair t.1 = 0 → t.1 = .one 0) :
    fund (fun y => 18 < Junction.bill B y) (Junction.bill B) + 2106 ≤
      54 * fund sibling (dark B) := by
  have a := forced h v same
  have b' := Vault.six216 h w
  have u := cap (A:=B) (fun y => 18 < Junction.bill B y)
  omega

theorem exported {B : List (Box 6)} (h : Double B) (w : Five B) (v : oddSlice B 0 none = raw)
    (same : ∀ t ∈ B, isPair t.1 = 0 → t.1 = .one 0) :
    180*4^6 + 4*census 1 1 (single B) + 140*census 1 1 (free B) +
      105*census 1 1 (residue B) + 270*fund (fun y => ¬sibling y) (dark B) +
      60*census 1 1 (Junction.high B) + 5*census 1 1 (Junction.spare B) + 10530 ≤
    180*(2^6*B.length) + 5*fund (fun y => ¬18 < Junction.bill B y) (Junction.bill B) := by
  have := reserve h w
  have := cut sibling (dark B)
  have := cut (fun y => 18 < Junction.bill B y) (Junction.bill B)
  have := robust h w v same
  omega

/-- In any dimension, clip the complementary windows at four before billing. -/
theorem across (P : Window d → Prop) (B : List (Box d)) :
    2^d * B.length ≤ fund P (count B) + 4*fund (fun x => ¬P x) (fun _ => 1) +
      fund (fun x => ¬P x) (residue B) := by
  have u := cut P (count B)
  rw [census_count] at u
  rw [←u,Nat.add_assoc]
  apply Nat.add_le_add_left
  unfold fund;rw [←census_mul,←census_add]
  apply census_mono;intro y
  by_cases a : P y
  · simp [a]
  simp only [a,not_false_eq_true,ite_true,residue,surplusMark]
  omega

theorem siblings : 4896 ≤ fund (fun x => ¬slice x) (residue L) := by
  have s : fund slice (count L) = 800 := by
    unfold slice;rw [fund_eq,census]
    change census 1 1 (fun w : Window 5 => 1 * count L (at5 w) + 1 * (0+0+0)) = _
    simp only [sync,N,Nat.one_mul,Nat.add_zero,census_count];rfl
  have n : fund slice (fun _ => 1) = 1024 := by
    unfold slice;rw [fund_eq,census]
    change census 1 1 (d:=5) (fun _ => 1) = _
    rw [census_const]
  have t := cut slice (fun _ => 1)
  rw [census_const] at t
  have a := across slice L
  rw [size] at a
  omega

theorem cleared : census 1 1 (Junction.bill L) + 4512 ≤
    21 * fund (fun x => ¬slice x) (residue L) := by
  have k : census 1 1 (Junction.bill L) ≤ census 1 1 (d:=6) (fun _ => 24) :=
    census_mono 1 1 (max_bill L)
  rw [census_const] at k
  exact (show ∀ u v : Nat, u ≤ 24*(1+3*1)^6 → 4896 ≤ v → u+4512 ≤ 21*v from
      fun u v a b => by omega) _ _ k siblings

end Ternary.VaultEx
