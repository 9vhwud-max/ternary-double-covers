import Ternary.SnowbuntingRepeated

/-! Apply full-unit refunds to both the unweighted and key-weighted graph bounds. -/
namespace Ternary.Skuabird
open Lower Chart
set_option maxHeartbeats 4440000
set_option maxRecDepth 4446

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
open Velvetwing
open Mountainjay
open Pochard
open Redshank
open Heronbill
variable {M : List (Box d)}
def Bank (L : List (Box d)) (k : Nat) :=
  2*(2^d*k) ≤ duos L (Snowbunting.saving L)

theorem average (h : Double L) (u : Bank L k) :
    9*2^d+k ≤ 2*CometInd.edges L+4*L.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 9,←Nat.mul_pow,show 2*2=4 by decide]
  have s := Snowbunting.global h
  unfold Bank at u
  omega

theorem flow (h : Double L) (u : Bank L k) :
    27*4^d+3*(2^d*k)+total L (runoff L)≤
      3*(2^d*(2*CometInd.edges L+4*L.length)) := by
  have g := Snowbunting.global h
  have a := leakage L
  rw [unevenTotal h] at a
  unfold Bank at u
  omega

theorem criterion (h : Double L) (u : Bank L k) :
    756*2^d+84*k ≤ 326*L.length+170*CometInd.edges L+exemptions 11 L := by
  have a := Heronbill.ceiling (Sandgrouse.partial_of_full h) eleven
  have s := flow h u
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add (2^d),Nat.mul_left_comm (2^d) 756,←Nat.mul_pow,show 2*2=4 by decide]
  grind

end Ternary.Skuabird
