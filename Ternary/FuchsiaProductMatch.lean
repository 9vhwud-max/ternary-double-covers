import Ternary.FuchsiaProductOriginal

/-! One observable intersection count. -/
namespace Ternary.FuchsiaProduct
open Cycle Lift
set_option maxHeartbeats 17600000
set_option maxRecDepth 17606

open Lower Chart SorrelOrder
open SorrelStep (leak)
open SorrelBand (Fee Plan Symbol Positive)
open SorrelTotal (fee load)
open SorrelScale (product rate cash)
open SorrelConstant (shrink)
open SorrelSum (tot)
variable {m n j l k : Nat} {a b c : Rat}
variable {A : List (Box n)} {B C : Box n} {s e : Side} {v : Bool}
open FuchsiaBasis
open FuchsiaStep
open FuchsiaRows
open FuchsiaRule
def cell (v : Bool) (s e : Side) :=
  let f := fun x => see v x s*see v x e
  f none+(f (some 0)+f (some 1)+f (some 2))

def common (v : Bool) (B C : Box n) :=
  census 1 1 (fun x => seen v x B*seen v x C)

theorem next (v : Bool) (B C : Box (n+1)) :
    common v B C=cell v B.1 C.1 * common v B.2 C.2 := by
  unfold common
  rw [census,←census_mul]
  apply congrArg
  funext x
  simp only [seen,cell,Nat.one_mul,Nat.add_mul]
  ac_rfl

end Ternary.FuchsiaProduct
