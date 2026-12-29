import Ternary.TuracoOdd

/-! Every mask has some surviving all-letter placement, where it is not needed. -/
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
theorem nonincrease (Q : List (Box d)) (X : Path (Fin d)) (i : Fin d) (u : Cut) :
    mass id Q ((i,u)::X) ≤ mass id Q X := by
  unfold Cisticola.mass
  induction Q with
  | nil => exact Nat.le_refl _
  | cons a Q ih =>
    rw [total_cons,total_cons]
    exact Nat.add_le_add (Rosella.monotone (fun t => (first_test.mp t).1)) ih

theorem salvage (Q : List (Box d)) (X : Path (Fin d)) (i : Fin d) :
    credit Q X≤Greylag.four (fun u => credit Q ((i,u)::X)) := by
  by_cases h : Trogon.Starred X
  · rw [credit,ite_eq_left h];omega
  have g (v : Fin 3) : ¬Trogon.Starred ((i,some v)::X) := by
    rintro ⟨k,y⟩
    exact h ⟨k,(List.mem_cons.mp y).resolve_left (by simp)⟩
  have y := mass_sum id Q X i
  have m := nonincrease Q X i none
  have t : Trogon.Starred ((i,none)::X) := ⟨i,List.mem_cons_self⟩
  simp only [Greylag.four,credit,ite_eq_right h,ite_eq_right (g _),ite_eq_left t] at y ⊢
  omega

theorem combine (s : Valid X) (f : Free X i) {n : Nat}
    (h : ∀ u, n*Crossbill.due A ((i,u)::X)+credit Q ((i,u)::X) ≤
            n*Crossbill.price A M ((i,u)::X)) :
    (2*n)*Crossbill.due A X+credit Q X ≤ (2*n)*Crossbill.price A M X := by
  have v := four_mono h
  rw [four_add,four_mul,four_mul,Crossbill.split] at v
  have t := Nat.mul_le_mul_left n (due_split s f A)
  have y := salvage Q X i
  rw [←Nat.mul_assoc, Nat.mul_comm n 2] at t
  rw [←Nat.mul_assoc n 2,Nat.mul_comm n 2] at v
  omega

end Ternary.Turaco
