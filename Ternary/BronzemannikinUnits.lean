import Ternary.HelmetshrikeDescend

/-! Round each dyadic partition cell up to the next available sixteenth. -/
namespace Ternary.Bronzemannikin
open Lower Chart
set_option maxHeartbeats 4940000
set_option maxRecDepth 4946

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar
open Rivertern
open Blackbun
open Yellowfront
open Oriolefinch
open Woodshrike
variable {j o : Fin 3} {N : List (Box d)}
open Malimbe
variable {D : Nat} {F : Box d → Box D}
open Brushfinch
open Helmetshrike Saltator Redhead Turnstone Weka
open Cisticola Forktail Stoneturner Frogmouth
open Active.Refine SupportCode Beacon Scaup
open Active.Refine.Foot.Offset.Carrier
open Mangotree Coppersmith Crestedlark

/-- Keep two exact sizes and group every smaller cell together. -/
def token (b c : Box d) := 4-Saltator.depth b c
def longCell (b c : Box d) := if 4≤Saltator.depth b c then 1 else 0

theorem bounds (g : live b c) (r : 2≤Saltator.depth b c) :
    token b c+2*longCell b c≤2 ∧
    2^d*(2*token b c)+longCell b c≤16*headcount b c ∧
    16*headcount b c≤2^d*(2*token b c+longCell b c) := by
  have h := first_bill g
  unfold token longCell
  by_cases e : 4≤Saltator.depth b c
  · have v := Nat.pow_le_pow_right (by decide : 0<2) e
    have u := Nat.mul_le_mul_right (headcount b c) v
    rw [h] at u
    have n : 0<headcount b c := by
      have w : 0<2^d := Nat.pow_pos (by decide)
      by_cases x : headcount b c=0
      · rw [x,Nat.mul_zero] at h;omega
      omega
    rw [ite_eq_left e,show 4-Saltator.depth b c=0 by omega]
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one]
    omega
  rcases (show Saltator.depth b c=2 ∨ Saltator.depth b c=3 by omega) with v|v <;>
    rw [v] at h ⊢ <;> simp <;> omega

theorem strict (g : live b c) (u : 16*headcount b c=2^d*(2*token b c+longCell b c)) :
    Saltator.depth b c≤4 := by
  by_cases w : 5≤Saltator.depth b c
  · have p := Nat.pow_le_pow_right (by decide : 0<2) w
    have m := Nat.mul_le_mul_right (headcount b c) p
    rw [first_bill g] at m
    unfold token longCell at u
    rw [ite_eq_left (by omega),show 4-Saltator.depth b c=0 by omega] at u
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at u
    have : 0<2^d := Nat.pow_pos (by decide)
    omega
  omega

theorem numeric {P Q T : Nat} (t : 0<T)
    (a : P+2*Q≤12) (l : T*(2*P)+Q≤16*T) (h : 16*T≤T*(2*P+Q)) :
    2*P+Q=16 ∧ 7≤P ∧ P≤8 := by
  rw [Nat.mul_comm 16 T] at l h
  have lo : 16≤2*P+Q := Nat.le_of_mul_le_mul_left h t
  have up : 2*P≤16 := Nat.le_of_mul_le_mul_left (c:=T) (by omega) t
  have y : P=8 → Q=0 := by
    intro k
    rw [k] at l
    omega
  omega

end Ternary.Bronzemannikin
