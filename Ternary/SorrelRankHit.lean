import Ternary.SorrelRankDirections

/-! Testing whether an occurrence can meet the resulting subcube. -/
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
def covers (x : Face n) (y z : Point n) := patch (relabel x z) y

def seen : {n : Nat} → Face n → Point n → Box n → Nat
  | 0,_,_,_ => 1
  | _+1,x,y,b =>
    (if x.1.isNone then b.1.hit y.1 else 1)*seen x.2 y.2 b.2

theorem useHit (x : Face n) (y z : Point n) (b : Box n)
    (h : hit b (covers x y z)=1) : seen x y b=1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold covers at h
    rw [hit,patch,relabel] at h
    have both {u v : Nat} (s : u*v=1) : u=1 ∧ v=1 :=
      ⟨Nat.eq_one_of_dvd_one ⟨v,s.symm⟩,Nat.eq_one_of_dvd_one ⟨u,by rw [Nat.mul_comm,s]⟩⟩
    have q := both h
    have u := ih x.2 y.2 z.2 b.2 q.2
    rw [seen,u,Nat.mul_one]
    cases e : x.1 with
    | none => simpa [e] using q.1
    | some _ => simp

end Ternary.SorrelRank
