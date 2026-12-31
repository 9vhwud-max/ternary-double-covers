import Ternary.BalanceExtendReduce

/-! Nonnegative physical point prices for the eight-entry grids. -/
namespace Ternary.BalanceSpread
open Cycle Lift
set_option maxHeartbeats 8430000
set_option maxRecDepth 8436

open Rustywing (Hue)
open Marshjay (Bits Colors)
open Bronzejay (Six Atlas Twice)
open TagProjection
open BalanceRigid (Grid Signed mass good bad)
open BalanceMatch (at3 Physical)
open BalanceExtend (Positive Cheap)
variable {d : Nat}
abbrev Cell := Hue × Hue × Hue
abbrev Profile := Six → Cell
abbrev Data := Six → Grid
abbrev Fees := List (Nat × Cell)

def applyAt (F : Grid) (t x : Cell) :=
  at3 F t.1 t.2.1 t.2.2 x.1 x.2.1 x.2.2

def charge : Fees → (Cell → Nat) → Nat
  | [],_ => 0
  | (k,a)::l,f => k*f a+charge l f

def scale : Fees → Nat
  | [] => 0
  | (k,_)::l => k+scale l

theorem add (l : Fees) (f g : Cell → Nat) :
    charge l (fun x => f x+g x)=charge l f+charge l g := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨k,a⟩
    simp only [charge,ih,Nat.mul_add]
    omega

theorem floor (l : Fees) (f : Cell → Nat) (T : Nat) (h : ∀ x, 3*T≤2*f x) :
    scale l*(3*T)≤2*charge l f := by
  induction l with
  | nil => simp [scale,charge]
  | cons p l ih =>
    rcases p with ⟨k,a⟩
    have q := Nat.mul_le_mul_left k (h a)
    rw [Nat.mul_left_comm k 2] at q
    rw [scale,Nat.add_mul,charge,Nat.mul_add 2]
    exact Nat.add_le_add q ih

end Ternary.BalanceSpread
