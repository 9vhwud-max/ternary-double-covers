import Ternary.SkatebirdChild

/-! Sum the line inequality in an arbitrary coordinate. -/
namespace Ternary.Skatebird
open Lower Chart
set_option maxHeartbeats 4170000
set_option maxRecDepth 4176

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}

theorem top (f : Window (d+1) → Nat) :
    census 1 1 f = census 1 1 (fun x : Window d => Greylag.four (fun u => f (u,x))) := by
  rw [census]
  simp only [Nat.one_mul,Greylag.four,census_add]
  omega

theorem transverse (f : Window (d+1) → Nat) (j : Fin (d+1)) :
    census 1 1 f = census 1 1 (fun x : Window d =>
      Greylag.four (fun u => f (extendAt x j u))) := by
  induction d with
  | zero =>
    rw [show j=0 by omega]
    exact top f
  | succ d ih =>
    cases j using Fin.cases with
    | zero => exact top f
    | succ j =>
      rw [top]
      rw [ih _ j]
      conv => rhs; rw [top (d:=d)]
      have r (u : Cut) (x : Window d) (v : Cut) :
          extendAt (α:=Cut) (n:=d+1) (u,x) j.succ v=(u,extendAt x j v) := rfl
      simp only [r,Greylag.four,census_add]
      omega

theorem transmit (h : Double L) (G : Switch d) (i : Fin d) :
    census 1 1 (need L i) ≤ census 1 1 (fun x => duos L (toll G i x)) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    rw [transverse _ i,transverse (fun x => duos L (toll G i x)) i]
    exact census_mono 1 1 (line h G i)

end Ternary.Skatebird
