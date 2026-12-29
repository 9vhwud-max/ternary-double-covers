import Ternary.CrakeLoss

/-! An exact mask repair criterion for the odd crossing tests of a whole path. -/
namespace Ternary.Firefinch
open Lower Chart
set_option maxHeartbeats 3310000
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
open Crake
variable {Q : List (Box d)} {e : Nat}
def Accepts (A M : List (Box d)) (X : Path (Fin d)) (e : Nat) :=
  ∀ x, Along X x → (e=0 ∨ External X x) → Paid A M x

def Mends (A M Q : List (Box d)) (X : Path (Fin d)) (e : Nat) :=
  ∀ x, Along X x → (e=0 ∨ External X x) → Crossed A M X x → 0<Active.count Q x

theorem exact_repair (h : Accepts A M X e) :
    Mends A M Q X e ↔ BillAt A (M++Q) X e := by
  constructor
  · intro a w t b
    by_cases v : Crossed A M X w
    · exact .inr (.inl (by rw [Stilts.append];have := a w t b v;omega))
    have z : Bill A M X w := Classical.byContradiction
      (fun r => v ((exact_loss (h w t b)).mp r))
    unfold Bill at z ⊢
    rw [Stilts.append]
    omega
  intro a w t b v
  have y := (exact_loss (h _ t b)).mpr v
  have z := a w t b
  unfold Bill at z y
  rw [Stilts.append] at z
  omega

theorem mass_cat (M Q : List (Box d)) (X : Path (Fin d)) :
    mass id (M++Q) X=mass id M X+mass id Q X := by
  simp [Cisticola.mass,total]

theorem limit (Q : List (Box d)) (X : Path (Fin d)) :
    mass id Q X≤Q.length := by
  induction Q with
  | nil => exact Nat.le_refl _
  | cons b Q ih =>
    unfold Cisticola.mass at ih ⊢
    rw [total_cons,List.length_cons]
    unfold unit at ih ⊢
    split <;> omega

theorem charge (s : Valid X) (p : FlareCut.Balanced A) (q : Weka.Below A)
    (b : X≠[]) (k : e≤1) (h : Accepts A M X e) (u : Mends A M Q X e) :
    2^(d-X.length)+unit (0<mass id A X) ≤
      mass id A X+mass id M X+mass id Q X+e := by
  have t := Crake.budget s p q (fun v => (b v).elim) k ((exact_repair h).mp u)
  rw [mass_cat] at t
  omega

end Ternary.Firefinch
