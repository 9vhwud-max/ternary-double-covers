import Ternary.NunbirdFull

/-! The four levels of a three-position window table. -/
namespace Ternary.Nunbird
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
variable {s : Pattern d}

def zeroes (f : Signal 3) := sumAt t0 f
def ones (f : Signal 3) := sumAt t1 f+sumAt t2 f+sumAt t3 f
def twos (f : Signal 3) := sumAt t4 f+sumAt t5 f+sumAt t6 f
def threes (f : Signal 3) := sumAt t7 f

theorem levels (f : Signal 3) :
    census 1 1 f=zeroes f+ones f+twos f+threes f := by
  simp only [zeroes,ones,twos,threes,t0,t1,t2,t3,t4,t5,t6,t7,
    sumAt,cut_def,Bool.false_eq_true,ite_false,ite_true,census,Nat.one_mul]
  omega

theorem weights (p : Twice P) :
    CometCore.weight P=zeroes (bit P)+ones (bit P)+twos (bit P)+threes (bit P) := by
  rw [CometCore.weight,funext (Greylag.same_bit p)]
  exact levels _

theorem point_total {s : Pattern 3} (h : fits P s) (p : Twice P) :
    2*threes (bit P)=2^width s*P.length := full h p

theorem point_cap (P : List (Box 3)) : threes (bit P)≤27 := by
  have e := sum_mono t7 (f:=bit P) (g:=fun _ => 1) (fun w => by unfold bit;omega)
  rw [sum_unit,Nat.mul_one] at e
  exact e

end Ternary.Nunbird
