import Ternary.SorrelExtendFamily

/-! Sampling some directions and leaving all others unrestricted. -/
namespace Ternary.SorrelRank
open Cycle Lift
set_option maxHeartbeats 15010000
set_option maxRecDepth 15016

variable {α ι : Type} {n m j k r : Nat} {a b : Rat}
open SorrelOrder
open SorrelColumn
open SorrelSum (tot)
open SorrelSeries (Letter)
open SorrelRestrict (third thirds)
open SorrelStep (leak)
open SorrelError (Face count)
open SorrelUnion (singletons vol span)
open SorrelVolume (tail low)
open SorrelOpener (stages band)
variable {A : List (Box n)}
open SorrelProfile (avg)
open SorrelVisual (patch)
open SorrelExtreme (bad charge)
open SorrelCore (Safe)
open SorrelSparse (toll Preserves)

open SorrelUnion (size thin)
open SorrelBand (Plan Positive Fee Symbol)
open SorrelPanel (half halves)
open SorrelSupply (bulk bulkPos)
open SorrelScale (product rate)
open SorrelTotal (load fee)
open SorrelConstant (total shrink)
open SorrelOpener (shrinkage)
def loose : {n : Nat} → Face n → Nat
  | 0,_ => 0
  | _+1,x => (if x.1.isNone then 0 else 1)+loose x.2

def singles : {n : Nat} → Box n → Nat
  | 0,_ => 0
  | _+1,b => thin b.1 + singles b.2

def relabel : {n : Nat} → Face n → Point n → Face n
  | 0,_,_ => ()
  | _+1,x,z => (if x.1.isNone then none else some z.1,relabel x.2 z.2)

theorem sum (x : Face n) : count x+loose x=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,loose]
    have u := ih x.2
    split <;> omega

theorem fixed (x : Face n) (z : Point n) : count (relabel x z)=count x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [count,relabel,count]
    cases h : x.1 <;> simp [ih]

end Ternary.SorrelRank
