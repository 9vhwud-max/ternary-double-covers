import Ternary.NeneOneTag

/-! A nonzero at the first pair star uses a full line. -/
namespace Ternary.Nene
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}
open Fruitcrow

/-- A point window. We keep this lemma local to the independent panel imports. -/
def here : {d : Nat} → Point d → Window d
  | 0,_ => ()
  | _+1,x => (some x.1,here x.2)

theorem trace_point (A : List (Box d)) (x : Point d) :
    total A (vol (here x))=tally A x := by
  change total A _=total A (fun b => hit b x)
  apply congrArg (total A)
  funext b
  clear A
  induction d with
  | zero => rfl
  | succ d ih =>
    change b.1.hit x.1 * vol (here x.2) b.2 = b.1.hit x.1 * hit b.2 x.2
    rw [ih]

theorem child_le (L : List (Box (d+1))) (a : Fin 3) (w : Window d) :
    total L (vol (d:=d+1) (some a,w)) ≤ total (Row L) (vol w) := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons b L ih =>
    have k : overlap (some a) b.1≤1 := by
      cases b.1 <;> simp [overlap,Side.hit] <;> split <;> decide
    have u := Nat.mul_le_mul_right (vol w b.2) k
    rw [Nat.one_mul] at u
    exact Nat.add_le_add u ih

/-- A live first low bit consumes the whole trigger line. -/
theorem full_line (e : Even L) (q : DoubleSide L) (w : Window d) :
    6*firstBit (Row L) w ≤ total L (vol (d:=d+1) (none,w)) := by
  have u := trace_sum L w
  have a := child_le L 0 w; have b := child_le L 1 w; have c := child_le L 2 w
  have j := e (some 0,w);have k := e (some 1,w);have z := e (some 2,w)
  rw [double_sum q] at u ⊢
  unfold firstBit sheet low
  omega

end Ternary.Nene
