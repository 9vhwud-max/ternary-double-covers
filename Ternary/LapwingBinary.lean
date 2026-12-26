import Ternary.LapwingBags

/-! Binary labels and translation counting without a dimension-dependent table. -/
namespace Ternary.Lapwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
variable {n d : Nat}

abbrev G (n : Nat) := Word Bool n

def zeroG : (n : Nat) → G n
  | 0 => ()
  | k+1 => (false, zeroG k)

def op : {n : Nat} → G n → G n → G n
  | 0,_,_ => ()
  | _+1,x,y => (Bool.xor x.1 y.1, op x.2 y.2)

theorem sym (x y : G n) : op x y = op y x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [op,Bool.xor_comm x.1 y.1,ih x.2 y.2]; rfl

theorem assoc (x y z : G n) : op (op x y) z = op x (op y z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [op,Bool.xor_assoc,ih]; rfl

theorem undo (x y : G n) : op (op x y) y = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have key (a b : Bool) : Bool.xor (Bool.xor a b) b = a := by revert a b; decide
    simp only [op,key,ih]; rfl

theorem right_comm (x y z : G n) : op (op x y) z = op (op x z) y := by
  rw [assoc,sym y z,← assoc]

theorem nil_right (x : G n) : op x (zeroG n) = x := by
  induction n with
  | zero => rfl
  | succ n ih => simp [op,zeroG,ih]; rfl

abbrev group (n : Nat) : List (G n) := words [false,true] n

theorem group_size (n : Nat) : (group n).length = 2^n := words_size [false,true] n

theorem shift_sum (f : G n → Nat) (u : G n) :
    total (group n) (fun x => f (op x u)) = total (group n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change total (words [false,true] (n+1)) _ = total (words [false,true] (n+1)) _
    rw [words_step,words_step]
    simp only [total_cons,total_nil,op,Nat.add_zero]
    have step (b : Bool) : total (words [false,true] n) (fun y => f (b,op y u.2)) =
        total (words [false,true] n) (fun y => f (b,y)) := ih (fun y => f (b,y)) u.2
    rw [step,step]
    cases u.1 <;> first | rfl | exact Nat.add_comm _ _

def atom : {n : Nat} → G n → Nat
  | 0,_ => 1
  | _+1,b => if b.1 then 0 else atom b.2

theorem atom_eq (b : G n) : atom b = if b = zeroG n then 1 else 0 := by
  induction n with
  | zero => rw [ite_eq_left (show b = zeroG 0 by rfl)]; rfl
  | succ n ih =>
    have e : b = zeroG (n+1) ↔ b.1 = false ∧ b.2 = zeroG n := by
      change (b.1,b.2) = (false,zeroG n) ↔ _
      exact Prod.mk.injEq _ _ _ _ |>.to_iff
    rw [atom,ih,e]
    cases b.1 <;> simp

theorem atom_sum (n : Nat) : total (group n) atom = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [group,words_step]
    simp [atom,total_const,group] at *
    exact ih

end Ternary.Lapwing
