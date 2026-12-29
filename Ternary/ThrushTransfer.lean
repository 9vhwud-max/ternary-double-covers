import Ternary.ThrushPrices

/-! Uniform control of all stages before the seventh cut count. -/
namespace Ternary.Thrush
open Lower Chart
set_option maxHeartbeats 3560000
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
variable {W : List (Window d)} {Y : List (Window (d+1))}
open Hornedowl
variable {b c e k : Nat}
open Mistletoebird
variable {R : Nat → Nat → Prop} {Z : List (Window d)}
open Flyeater
variable {q₀ w₀ w s m a : Nat}
theorem transfer (n : 3≤k) (h : r+s=7) (v : 1≤s) (l : 1≤c)
    (u : bill k c q₀ w₀ q w < 12*4^k) :
    bill (k+s) 2 q₀ w₀ q w < (Goosander.value r-2^r)*4^(k+s) := by
  have p : 0<(3+s)*2^s := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have g := Nat.lt_of_le_of_lt (earlier v l n) (Nat.mul_lt_mul_of_pos_left u p)
  rw [←Nat.mul_assoc] at g
  have t := Nat.lt_of_lt_of_le g (Nat.mul_le_mul_right _ (margin r s h v))
  apply Nat.lt_of_mul_lt_mul_left (a:=3)
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_eq t (by ac_rfl)

theorem binary (r k : Nat) : 2^k * 2^(r+k)=2^r*4^k := by
  rw [Nat.pow_add,show 4=2*2 by decide,Nat.mul_pow]
  ac_rfl

theorem estimate (t : m≤2^(r+k)) (l : 2^r≤b) (z : bill k c q₀ w₀ q w <
    (b-2^r)*4^k+e*3^k) :
    2^k*(m+2*q₀)+c*w₀+k*(2^k*2*q+c*w)<b*4^k+e*3^k := by
  have y := Nat.mul_le_mul_left (2^k) t
  rw [binary] at y
  have v := Nat.mul_le_mul_right (4^k) l
  unfold bill price at z
  rw [Nat.sub_mul] at z
  rw [Nat.mul_add,←Nat.mul_assoc (2^k) 2]
  omega

end Ternary.Thrush
