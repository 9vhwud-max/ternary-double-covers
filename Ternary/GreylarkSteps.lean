import Ternary.PintailRank

/-! The cost of choosing all eight columns before deletion, including a prior deletion. -/
namespace Ternary.Greylark
open Lower Chart
set_option maxHeartbeats 3520000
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
open Weka
variable {i : Fin d} {x : Window d}
open Browncreeper
variable {D Q : List (Box d)} {J K : List (Fin d)} {q r : Nat}
open Goosander Pintail
theorem comparison (r : Nat) (n : r≤7) :
    6*133+59*(7-r)≤6*value r*2^(7-r) := by
  have a : ∀ j : Fin 8, 6*133+59*(7-j.val)≤6*value j.val*2^(7-j.val) := by
    decide +kernel
  exact a ⟨r,by omega⟩

theorem thresholds (s : 7≤d) (n : r≤7)
    (t : A.length+2*(D.length+(d-7)*q)<133*2^(d-7))
    (u : 12*q≤59*2^(d-7)) : Room A D q r := by
  refine ⟨value r,Goosander.valid r (by omega),?_⟩
  have c := Nat.mul_le_mul_right (2^(d-7)) (comparison r n)
  have y := Nat.mul_le_mul_right (7-r) u
  rw [Nat.add_mul] at c
  have m : d-r=(d-7)+(7-r) := by omega
  have z : (d-r)*q=(d-7)*q+(7-r)*q := by rw [m,Nat.add_mul]
  have e : 6*133*2^(d-7)+59*2^(d-7)*(7-r)≤6*(value r*2^(d-r)) := by
    rw [show d-r=7-r+(d-7) by omega,Nat.pow_add]
    rw [show 59*2^(d-7)*(7-r)=59*(7-r)*2^(d-7) by ac_rfl]
    apply Nat.le_trans c
    exact Nat.le_of_eq (by ac_rfl)
  rw [z]
  rw [Nat.mul_assoc 12,Nat.mul_comm q] at y
  omega

theorem eight_fixed (h : Browncreeper.Lit A) (s : 7≤d)
    (t : A.length+2*(D.length+(d-7)*q)<133*2^(d-7))
    (u : 12*q≤59*2^(d-7)) :
    ∃ J : List (Fin d), J.Nodup ∧ J.length=8 ∧ Isolates A D q J :=
  Pintail.select h (fun _ n => thresholds s (by omega) t u)

end Ternary.Greylark
