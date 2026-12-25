import Ternary.MerlinBridge

/-! An unconditional five-axis price and the last possible six-axis profile at depth 22. -/
namespace Ternary.Merlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit price Five
open Ibis hiding degree
open Wagtail hiding ledger room
open Finch
open Spruce (Ten)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}

open Wren (room)

theorem at_ten (h : Double L) (a : C L 0=0) (b : C L 1=3) (c : C L 2=10) :
    13≤C L 3 := by
  obtain ⟨s,y,r⟩ := star h a b
  obtain ⟨o,H⟩ := getHub h a b y r
  have := exclude_hub H c
  have := Zinc.rank_gap h a b
  have := Hazel.mod32 h
  omega

theorem three_lines (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    8≤C L 2 ∧ 12≤C L 2+4*Petrel.gap L := by
  have g := Petrel.gap_eq h
  have t := Skylark.weight_scale h
  unfold Skylark.low at t
  have p := (Petrel.free h a).2.2.2 b
  have := Hazel.mod32 h
  have := at_ten h a b
  omega

theorem min_three (h : Double L) (a : C L 0=0) : 3≤C L 1 := by
  have t := Wren.low_parity h
  obtain ⟨s,e⟩ := find_odd (Xi L) (by rw [sum_Xi]; omega)
  have n := Xi_no_one h a s
  have z := sumI_ge (Xi L) s
  rw [sum_Xi] at z
  omega

theorem new_price (h : Double L) :
    78 ≤ 13*C L 0+2*Petrel.premium L+4*C L 1+8*Petrel.gap L := by
  have u := Wren.low_parity h
  by_cases a : C L 0=0
  · have z := min_three h a
    by_cases b : C L 1=3
    · have := three_lines h a b; unfold Petrel.premium; omega
    have := (Petrel.free h a).2.1; omega
  by_cases a' : C L 0=2
  · by_cases b : C L 1=0
    · have := (Petrel.paid h a').1 b; unfold Petrel.premium; omega
    have := (Petrel.low_two h a').2
    unfold Petrel.weak at this; split at this <;> omega
  by_cases w : C L 0=4
  · have := (Petrel.low_four h w).2; omega
  omega

theorem five (h : Double L) :
    82≤7*C L 0+6*C L 1+4*C L 2+2*C L 3 := by
  have p := new_price h
  have g := Petrel.gap_eq h
  have t := Skylark.weight_scale h
  unfold Skylark.low at t
  unfold Petrel.premium at p
  omega

theorem six {A : List (Box 6)} (h : Double A) :
    1476≤42*C A 0+44*C A 1+40*C A 2+30*C A 3+16*C A 4 := by
  have v := Hazel.lift_four (d:=5) (a:=7) (b:=6) (c:=4) (t:=2) (m:=82) h
    (fun _ g => five g)
  omega

theorem last {A : List (Box 6)} (h : Double A) :
    Skylark.W A+22=10*A.length ↔
      C A 0=0 ∧ C A 1=3 ∧ C A 2=11 ∧ C A 3=20 ∧ C A 4=20 := by
  have u := six h
  rw [Magpie.three h]
  unfold Magpie.Short
  constructor
  · rintro ⟨a,b,⟨c,t,e⟩|⟨c,t,e⟩|⟨c,t,e⟩⟩ <;> omega
  · rintro ⟨a,b,c,t,e⟩; exact ⟨a,b,.inl ⟨c,t,e⟩⟩

end Ternary.Merlin
