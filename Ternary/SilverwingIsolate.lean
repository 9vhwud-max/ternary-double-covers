import Ternary.SilverwingRemaining

/-! A universally split axis contributes exactly one node mark before cutting. -/
namespace Ternary.Silverwing
open Lower Chart
set_option maxHeartbeats 4290000
set_option maxRecDepth 4296

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}
open Mangotree Turnstone Chart.Step
variable {r : Layout d}
open Crestedlark
variable {k : Nat}
variable {p q : Nat}
open Coppersmith Duskywing
variable {A B : List (Box d)}
open Silverbill
open Waterthrush
variable {I : List (Fin d)}
theorem isolate (f : Fin d → Nat) (i : Fin d) :
    sumI f=f i+sumI (fun j => if j=i then 0 else f j) := by
  have e : f=fun j => (if j=i then 1 else 0)*f i+(if j=i then 0 else f j) := by
    funext j
    by_cases v : j=i <;> simp [v]
  rw [congrArg sumI e,sumI_add,Crestedlark.multiply,sumI_delta,Nat.one_mul]

theorem peel (f : FullSplit b A i) (z : i∉I) (x : Window d) :
    score I b A x=Waterthrush.bit b A x+score (i::I) b A x := by
  have t := isolate (fresh I b A x) i
  have h : (fun j => if j=i then 0 else fresh I b A x j)=fresh (i::I) b A x := by
    funext j
    by_cases v : j=i <;> simp [v,fresh]
  rw [h,show fresh I b A x i=Waterthrush.bit b A x by
    simp [fresh,z,at_split f]] at t
  exact t

theorem start (b : Box d) (A : List (Box d)) : billOf [] b A=costOf b A := by
  have a : clipped [] b A=net b A := by
    funext x
    have e : fresh [] b A x=fun i => localBit A b x i := by funext i;simp [fresh]
    rw [clipped,score,e,net,polarity]
  rw [billOf,a];rfl

end Ternary.Silverwing
