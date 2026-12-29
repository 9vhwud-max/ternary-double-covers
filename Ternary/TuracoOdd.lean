import Ternary.TodyDescent

/-! A single mask list charges a fixed parity character on every assignment of its axes. -/
namespace Ternary.Turaco
open Lower Chart
set_option maxHeartbeats 3380000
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
open Firefinch
open Greatauk
open Crossbill
variable {o : Nat} {D P : List (Box o)} {g : Fin o → Fin d}
open Tody
variable {J : List (Fin d)}
/-- A parity character on the actual unmarked windows. -/
def Odd (A M : List (Box d)) (J : List (Fin d)) (x : Window d) :=
  Active.count A x=0 ∧ Active.count M x=0 ∧ hits A J x%2=1

def Shields (A M Q : List (Box d)) (J : List (Fin d)) :=
  ∀ w, Odd A M J w → 0<Active.count Q w

theorem ignore_letters (A : List (Box d)) {x : Window d} (a : Along X x) :
    hits A (X.map Prod.fst) x=hits A (stars X) x := by
  induction X with
  | nil => rfl
  | cons e X ih =>
    obtain ⟨i,u⟩ := e
    have m := ih (fun _ t => a _ (List.mem_cons_of_mem _ t))
    rw [List.map_cons]
    cases u with
    | none =>
      change hits A (i::_) x=hits A (i::stars X) x
      unfold hits at m ⊢
      rw [total_cons,total_cons,m]
    | some v =>
      have z : ¬Weka.Pressure A i x := by
        intro p
        have t : axis x i=some v := a _ List.mem_cons_self
        rw [p.1] at t
        contradiction
      change hits A (i::_) x=hits A (stars X) x
      unfold hits at m ⊢
      rw [total_cons,no z,m,Nat.zero_add]

theorem blanket (q : Shields A M Q (X.map Prod.fst)) : Mends A M Q X 0 := by
  intro w a _ u
  apply q
  unfold Odd
  rw [ignore_letters A a]
  exact u

theorem plain (r : Critical A M) (s : Valid X) (b : X≠[]) (z : ¬Trogon.Starred X) :
    Crossbill.due A X ≤ Crossbill.price A M X := by
  apply r.below M X s b
  apply (criterion (e:=0) (X:=X) (fun w _ _ => r.paid w)).mpr
  intro w _ _ t
  obtain ⟨i,m,_⟩ := Cattleegret.witness _ _ _ t.2.2
  exact z ⟨i,starts X i m⟩

noncomputable def credit (Q : List (Box d)) (X : Path (Fin d)) :=
  if Trogon.Starred X then 0 else mass id Q X

theorem leaf (r : Critical A M) (s : Valid X) (b : X≠[])
    (q : Shields A M Q (X.map Prod.fst)) :
    Crossbill.due A X+credit Q X≤Crossbill.price A (M++Q) X := by
  unfold credit
  split
  · rw [Nat.add_zero]
    apply r.below _ X s b
    exact (exact_repair (fun w _ _ => r.paid w)).mp (blanket q)
  next t =>
    have y := plain r s b t
    unfold Crossbill.price at *
    rw [mass_cat]
    omega

end Ternary.Turaco
