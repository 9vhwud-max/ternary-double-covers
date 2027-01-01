import Ternary.SorrelCountedLift

/-! A full cube average with singleton compensation. -/
namespace Ternary.SorrelMany
open Cycle Lift
set_option maxHeartbeats 15120000
set_option maxRecDepth 15126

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

open SorrelRank (loose singles relabel covers)
variable {x : Face n} {u v : Box n}
open SorrelCounted (poor checkBox)
open SorrelPanel (half halves)
open SorrelUnion (thin)
theorem paid (s : Side) :
    2^thin s*((s.hit 0:Rat)+s.hit 1+s.hit 2)=2 := by
  rw [SorrelVisual.side,span]
  cases s <;> simp only [thin,SorrelUnion.size] <;> decide +kernel

theorem single (b : Box n) :
    3^n*(2^singles b*avg (n:=n) (fun y => (hit b y:Rat)))=2^n := by
  induction n with
  | zero => change (3:Rat)^0*(2^0*1)=2^0; decide +kernel
  | succ n ih =>
    rw [avg,singles,pAdd,Rat.pow_succ (3:Rat),Rat.pow_succ (2:Rat) n]
    simp only [hit,Rat.natCast_mul,SorrelProfile.scale]
    calc
      _ = (3*third)*(2^thin b.1*((b.1.hit 0:Rat)+b.1.hit 1+b.1.hit 2))*
            (3^n*(2^singles b.2*avg (n:=n) (fun y => (hit b.2 y:Rat)))) := by grind
      _ = _ := by rw [thirds,paid,ih,Rat.one_mul,Rat.mul_comm]

end Ternary.SorrelMany
