import Ternary.RazorbillBoard

/-! A degree bound phrased entirely as XOR sums with small supports. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

abbrev Site (α : Type) := Bool × α

def readBit (p : Pairing α) (c : Site α) : Bool :=
  if c.1 then p.2 c.2 else p.1 c.2

def Controls (J : List (Site α)) (f : Pairing α → Bool) : Prop :=
  ∀ x y, (∀ c ∈ J, readBit x c = readBit y c) → f x = f y

/-- XOR sums of functions of at most n of the displayed variables.
    This definition needs no polynomial or ring library. -/
inductive Low (n : Nat) : (Pairing α → Bool) → Prop
  | atom {J : List (Site α)} {f} : J.length ≤ n → Controls J f → Low n f
  | add {f g} : Low n f → Low n g → Low n (fun x => Bool.xor (f x) (g x))

variable {f g : Pairing α → Bool}

theorem Low.raise (h : Low r f) (m : r ≤ s) : Low s f := by
  induction h with
  | atom t q => exact .atom (Nat.le_trans t m) q
  | add _ _ a b => exact .add a b

theorem const_low (b : Bool) : Low (α := α) n (fun _ => b) :=
  .atom (J := []) (Nat.zero_le _) (fun _ _ _ => rfl)

theorem bit_low (c : Site α) : Low 1 (fun p => readBit p c) :=
  .atom (J := [c]) (by simp) (fun _ _ h => h c (by simp))

theorem Low.mul (u : Low r f) (v : Low s g) : Low (r+s) (fun x => f x && g x) := by
  have l (a b c : Bool) : (Bool.xor a b && c) = Bool.xor (a && c) (b && c) := by
    revert a b c; decide
  have k (a b c : Bool) : (a && Bool.xor b c) = Bool.xor (a && b) (a && c) := by
    revert a b c; decide
  induction u with
  | @atom J F t q =>
    induction v with
    | @atom K G a b =>
      refine .atom (J := J ++ K) (by simp; omega) ?_
      intro x y h
      change (F x && G x) = (F y && G y)
      rw [q x y (fun i e => h i (List.mem_append.mpr (.inl e))),
        b x y (fun i e => h i (List.mem_append.mpr (.inr e)))]
    | add _ _ a b => simp only [k]; exact .add a b
  | add _ _ a b => simp only [l]; exact .add a b

theorem parity_low (A : List β) (f : β → Pairing α → Bool)
    (h : ∀ i, Low n (f i)) : Low n (fun w => parity A (fun i => f i w)) := by
  induction A with
  | nil => exact const_low false
  | cons i A ih => exact .add (h i) ih

theorem every_low (A : List β) (f : β → Pairing α → Bool)
    (h : ∀ i, Low 2 (f i)) :
    Low (2*A.length) (fun w => every A (fun i => f i w)) := by
  induction A with
  | nil => exact const_low true
  | cons i A ih =>
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact (h i).mul ih

end Ternary.Razorbill
