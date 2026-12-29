import Ternary.CattleegretFire

/-! The exact residual filling predicate is determined by the parity of assigned pressures. -/
namespace Ternary.Crake
open Lower Chart
set_option maxHeartbeats 3300000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {B : List (Box d)} {V : List (Box (d+1))}
open Treecreeper
variable {X : Path (Fin d)} {j : Fin (d+1)} {u : Cut}
open Broadbill Fernbird
variable {i : Fin d} {N : List (Box d)} {Y : Path (Fin d)}
open Songlark Treepie
open Tinkerbird
open Trogon Elepaio
open Redstart
open Stilts
open Wheatears
open Cattleegret
/-- Read the residual test directly in the original dimension. The pressure
term matters only where neither list has an odd intersection. -/
def Bill (A M : List (Box d)) (X : Path (Fin d)) (x : Window d) :=
  0<Active.count A x ∨ 0<Active.count M x ∨
    (CometCore.bit A x + hits A (stars X) x)%2=1

theorem terminal (A M : List (Box d)) (x : Window d) :
    Bill A M [] x ↔ Paid A M x := by
  unfold Bill Paid NovaCover.mark CometCore.bit
  rw [show hits A (stars []) x=0 by rfl]
  split <;> omega

theorem shifted (p : FlareCut.Balanced L) (j : Fin (d+1)) (u : Cut) (X : Path (Fin d))
    {x : Window d} (z : Active.count L (extendAt x j u)=0) :
    (CometCore.bit L (extendAt x j u)+
      hits L (stars ((j,u)::relabel (old j) X)) (extendAt x j u))%2 =
    (CometCore.bit (takeCut L j u) x+hits (takeCut L j u) (stars X) x)%2 := by
  cases u with
  | some v =>
    change (_+hits L (stars (relabel (old j) X)) _)%2=_
    rw [Wheatears.rename,project,LimeHue.fixedBit]
    rfl
  | none =>
    change (_+hits L (j::stars (relabel (old j) X)) _)%2=_
    rw [Wheatears.rename,digit p z]
    have t : hits L (j::(stars X).map (old j)) (extendAt x j none) =
        unit (Weka.Pressure L j (extendAt x j none))+hits (singles L j) (stars X) x := by
      change unit _+hits L ((stars X).map (old j)) _=_
      rw [project];rfl
    rw [t]
    change _=(CometCore.bit (singles L j) x+hits (singles L j) (stars X) x)%2
    omega

theorem cut (p : FlareCut.Balanced L) (U : List (Box (d+1))) (x : Window d)
    (j : Fin (d+1)) (u : Cut) (X : Path (Fin d)) :
    Bill L U ((j,u)::relabel (old j) X) (extendAt x j u) ↔
    Bill (takeCut L j u) (takeCut U j u) X x := by
  unfold Bill
  by_cases e : Active.count L (extendAt x j u)=0
  · rw [shifted p j u X e,count_cut,count_cut]
  have a := Nat.pos_of_ne_zero e
  rw [count_cut] at a
  rw [count_cut]
  exact iff_of_true (.inl a) (.inl a)

end Ternary.Crake
