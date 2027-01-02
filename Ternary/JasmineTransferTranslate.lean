import Ternary.JasmineTransferChoose

/-! Compare with a dimension-normalized tolerance. -/
namespace Ternary.JasmineTransfer
open Cycle Lift
set_option maxHeartbeats 19270000
set_option maxRecDepth 19276

variable {q n j c r D : Nat}
open JasmineRounding
open JasmineMargin JasmineJoint
open Lower Chart FuchsiaSpread
variable {A : List (Box n)} {x : Window n}
def Close (q : Nat) (A : List (Box n)) (x : Window n) : Prop :=
  ∀ B∈A, ∀ C∈A, vol x B=1 → vol x C=1 →
    q*contrary B C<q*loss C B+n ∧ q*loss C B<q*contrary B C+n

theorem translate {a : Nat} (p : 0<q) (t : q*a≤n) (z : Uniform a A x) :
    Close q A x := by
  intro B b C c e f
  have r := z B b C c e f
  have s := Nat.mul_lt_mul_of_pos_left r.1 p
  have u := Nat.mul_lt_mul_of_pos_left r.2 p
  rw [Nat.mul_add] at s u
  omega

end Ternary.JasmineTransfer
