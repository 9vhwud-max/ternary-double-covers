import Ternary.CrakeTest

/-! Exactly the odd assigned pressure sets cause lost tests where neither list marks. -/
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
/-- All unmarked failures, including those canceled by several pressures. -/
def Crossed (A M : List (Box d)) (X : Path (Fin d)) (w : Window d) :=
  Active.count A w=0 ∧ Active.count M w=0 ∧ hits A (stars X) w%2=1

theorem exact_loss {w : Window d} (a : Paid A M w) :
    ¬Bill A M X w ↔ Crossed A M X w := by
  unfold Bill Crossed
  unfold Paid NovaCover.mark at a
  unfold CometCore.bit at *
  split at a <;> omega

theorem criterion (h : ∀ w, Along X w → (e=0 ∨ External X w) → Paid A M w) :
    BillAt A M X e ↔
    ∀ w, Along X w → (e=0 ∨ External X w) → ¬Crossed A M X w := by
  constructor
  · intro p x a b c
    exact (exact_loss (h x a b)).mpr c (p x a b)
  intro g x a b
  exact Classical.byContradiction (fun c => g _ a b ((exact_loss (h x a b)).mp c))

theorem necessity (s : Valid X) (p : FlareCut.Balanced A) (q : Weka.Below A)
    (b : X≠[]) (k : e≤1)
    (h : ∀ w, Along X w → (e=0 ∨ External X w) → Paid A M w)
    (c : mass id A X+mass id M X+e<2^(d-X.length)+unit (0<mass id A X)) :
    ∃ w, Along X w ∧ (e=0 ∨ External X w) ∧ Crossed A M X w := by
  apply Classical.byContradiction
  intro a
  have t := (criterion h).mpr (fun w m u y => a ⟨w,m,u,y⟩)
  exact Nat.not_lt_of_ge (Crake.budget s p q (fun v => (b v).elim) k t) c

end Ternary.Crake
