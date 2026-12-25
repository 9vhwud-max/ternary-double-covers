import Ternary.CanaryLeast

/-! Capacity of one coordinate, accounting for both the cap and the total. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
def deuce (x : Nat) := x/2
def potdeuce (p q : Nat) := if p+q<2 then 0 else (p+2*q)/2

theorem deuce_sum {p q x y z : Nat} (h : Rib p q x y z) :
    deuce x+deuce y+deuce z≤potdeuce p q := by
  unfold Rib at h
  unfold deuce potdeuce; split <;> omega

def trio (x : Nat) := x/3
def pottrio (p q : Nat) := if p+q<3 then 0 else (p+2*q)/3

theorem trio_sum {p q x y z : Nat} (h : Rib p q x y z) :
    trio x+trio y+trio z≤pottrio p q := by
  unfold Rib at h
  unfold trio pottrio; split <;> omega

def quad (x : Nat) := x/4
def potquad (p q : Nat) := if p+q<4 then 0 else (p+2*q)/4

theorem quad_sum {p q x y z : Nat} (h : Rib p q x y z) :
    quad x+quad y+quad z≤potquad p q := by
  unfold Rib at h
  unfold quad potquad; split <;> omega

def sext (x : Nat) := x/6
def potsext (p q : Nat) := if p+q<6 then 0 else (p+2*q)/6

theorem sext_sum {p q x y z : Nat} (h : Rib p q x y z) :
    sext x+sext y+sext z≤potsext p q := by
  unfold Rib at h
  unfold sext potsext; split <;> omega

def face (x : Nat) := if x<2 then 0 else x
def potface (p q : Nat) := if p+q<2 then 0 else p+2*q

theorem face_sum {p q x y z : Nat} (h : Rib p q x y z) :
    face x+face y+face z≤potface p q := by
  unfold Rib at h
  unfold face potface; split <;> split <;> split <;> split <;> omega

end Ternary.Canary
