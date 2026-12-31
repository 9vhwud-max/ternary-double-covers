import Ternary.AmberjayGaps

/-! Local binary prices with a fixed total over the cube. -/
namespace Ternary.Windjay
open Cycle Lift
set_option maxHeartbeats 7200000
set_option maxRecDepth 7206

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay

/-- Product of nonnegative local prices. -/
def ticket : {n : Nat} → Colors n → Box n → Bits n → Nat
  | 0,_,_,_ => 1
  | _+1,e,b,x => price (e 0) b.1 (x 0) * ticket (cut e) b.2 (cut x)

def factors (e : Colors d) (b : Box d) (x : Bits d) : Fin d → Int :=
  fun i => price (e i) (coord b i) (x i)

theorem integral (e : Colors d) (b : Box d) (x : Bits d) :
    (ticket e b x : Int)=mulAll (factors e b x) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ticket,Int.natCast_mul,mulAll,ih]
    rfl

theorem edit (e : Colors d) (b : Box d) (x : Bits d) (i : Fin d) (a : Bool) :
    factors e b (put x i a)=put (factors e b x) i (price (e i) (coord b i) a) := by
  funext l
  by_cases n : l=i <;> simp [factors,put,n]

theorem cell (e : Colors d) (b : Box d) (x : Bits d) {i j : Fin d} (n : i≠j)
    (a c : Bool) : (ticket e b (put (put x j c) i a) : Int)=
      (price (e i) (coord b i) a : Int) * price (e j) (coord b j) c *
        rest i j (factors e b x) := by
  rw [integral,edit,edit,two_factors _ n]

theorem uniform (e : Colors d) (b : Box d) : area (ticket e b)=2^d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have m (a : Bool) :
        (fun x => ticket e b (grow a x))=
        fun x => price (e 0) b.1 a*ticket (cut e) b.2 x := rfl
    rw [area,m,m,Marshjay.mul,Marshjay.mul,ih,←Nat.add_mul,
      Nat.add_comm (price _ _ false),both,Nat.pow_succ,Nat.mul_comm]

end Ternary.Windjay
