import Ternary.ForkCellsSeparate

/-! Multiply two ordered families of actual boxes. -/
namespace Ternary.ForkBoard
open Cycle Lift
set_option maxHeartbeats 9210000
set_option maxRecDepth 9216

open Greyshrike (glue glue_hit)
variable {α β γ : Type} {r s t : Nat}
open ForkCells (rect)
def prod (U : List (Box t)) (V : List (Box r)) : List (Box (r+t)) :=
  (rect U V).map fun z => glue z.1 z.2

theorem size (U : List (Box t)) (V : List (Box r)) :
    (prod U V).length=U.length*V.length := by
  rw [prod,List.length_map,ForkCells.length]

theorem chart (U : List α) (V : List β) (p : α → Box t) (q : β → Box r) :
    (rect U V).map (fun z => glue (p z.1) (q z.2))=prod (U.map p) (V.map q) := by
  rw [prod,←ForkCells.image,List.map_map]
  rfl

theorem row (a : Box t) (V : List (Box r)) (x : Point (r+t)) :
    tally (V.map (glue a)) x=hit a (splitPoint r t x).1*tally V (splitPoint r t x).2 := by
  induction V with
  | nil => simp [tally]
  | cons b V ih =>
    change hit (glue a b) x+tally (V.map (glue a)) x=
      _*(hit b _+tally V _)
    rw [glue_hit,ih,Nat.mul_add]

theorem amount (U : List (Box t)) (V : List (Box r)) (x : Point (r+t)) :
    tally (prod U V) x=tally U (splitPoint r t x).1*tally V (splitPoint r t x).2 := by
  induction U with
  | nil => simp [tally,prod,rect]
  | cons a U ih =>
    have u : prod (a::U) V=V.map (glue a)++prod U V := by
      simp [prod,ForkCells.cons,List.map_map,Function.comp_def]
    rw [u,count_join,row,ih]
    change _=(hit a _+tally U _)*_
    rw [Nat.add_mul]

end Ternary.ForkBoard
