import Ternary.SlimbillCut

/-! The star-lit floor on four axes rises to twenty-one. -/
namespace Ternary.Slimbill
open Lower Chart
set_option maxHeartbeats 5640000
set_option maxRecDepth 5646

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird
open Lyrebirdfinch
open Blacktop
open Antvireo

theorem top_cost {L : List (Box 4)} (h : StarLit L) (z : C L 0=0) :
    2*C L 4+657≤5*sumI (width L) := by
  obtain ⟨i,r⟩ := pointed_cut h z
  have t (v) := pointed_cost (letters h i v) (r v)
  have a := t 0
  have b := t 1
  have c := t 2
  have m : 2*C L 4≤sum3 (fun v => C (restrictList L i v) 3) := top_bills L i
  have e : width L i+99≤sumI (width L) :=
    other_widths (b:=11) (fun _ => three) h i
  rw [width_sum,sum3] at e
  rw [sum3] at m
  omega

theorem four {L : List (Box 4)} (h : StarLit L) : 21≤L.length := by
  have l := Treepipit.four h
  by_cases m : L.length=20
  · obtain ⟨z,u,v⟩ := pressure_four h m
    have := top_cost h z
    omega
  omega

end Ternary.Slimbill
