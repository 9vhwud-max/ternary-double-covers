import Ternary.DunlinEight

/-! The fifteen cheap low-rank rows of an actual six-dimensional double cover. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

def rate (L : List (Box 6)) :=
  14*C L 0+10*C L 1+6*C L 2+3*C L 3+C L 4

/-- The exceptional rows. Nothing here asserts realizability. -/
def Fifteen (a b c t e : Nat) : Prop :=
  (a=0 ∧ b=3 ∧ (
    (c=11 ∧ ((t=20 ∧ (e=22 ∨ e=24)) ∨ (t=22 ∧ (e=17 ∨ e=19)) ∨ (t=24 ∧ e=12))) ∨
    (c=13 ∧ ((t=17 ∧ e=21) ∨ (t=19 ∧ e=16))) ∨
    (c=15 ∧ t=12 ∧ e=25) ∨ (c=17 ∧ t=5 ∧ e=34))) ∨
  (a=0 ∧ b=5 ∧ (
    (c=8 ∧ ((t=19 ∧ e=25) ∨ (t=21 ∧ e=20))) ∨
    (c=10 ∧ t=14 ∧ e=29))) ∨
  (a=0 ∧ b=7 ∧ c=5 ∧ t=16 ∧ e=33) ∨
  (a=2 ∧ b=0 ∧ ((c=12 ∧ t=20 ∧ e=20) ∨ (c=14 ∧ t=15 ∧ e=24)))

def rare (L : List (Box 6)) := Fifteen (C L 0) (C L 1) (C L 2) (C L 3) (C L 4)

set_option maxHeartbeats 3000000 in
theorem classify {L : List (Box 6)} (h : Double L)
    (q : rate L < 182) : rare L := by
  have u := Wigeon.first h
  have v := Wigeon.second h
  have j := Merlin.six h
  have t := Skylark.top_lift h
  have k := Petrel.six h
  have r := Hazel.mod32 h
  have g := Hazel.base_price h
  have p := Avocet.even_price (by decide) (by decide) h
  unfold rate at q
  have bnd : 11*C L 0+6*C L 1+2*C L 2≤52 := by omega
  have l : 95*C L 0+62*C L 1+28*C L 2+8*C L 3≤702 := by omega
  unfold rare Fifteen
  by_cases a : C L 0=0
  · have w : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 := by omega
    rcases w with b|b|b
    · left; refine ⟨a,b,?_⟩
      have c : C L 2=11 ∨ C L 2=13 ∨ C L 2=15 ∨ C L 2=17 := by omega
      rcases c with c|c|c|c
      · left; refine ⟨c,?_⟩
        have := Wagtail.six h a b c
        have y : C L 3=20 ∨ C L 3=22 ∨ C L 3=24 := by omega
        rcases y with y|y|y <;> omega
      · right; left; refine ⟨c,?_⟩
        have := (Magpie.six h a b).1 c
        have y : C L 3=17 ∨ C L 3=19 := by omega
        rcases y with y|y <;> omega
      · have := (Magpie.six h a b).2 c; omega
      · omega
    · right; left; refine ⟨a,b,?_⟩
      have c : C L 2=8 ∨ C L 2=10 := by omega
      rcases c with c|c
      · have := Petrel.at_eight h a b c
        have y : C L 3=19 ∨ C L 3=21 := by omega
        rcases y with y|y <;> omega
      · have := Petrel.at_ten h a b c; omega
    · right; right; left
      have := Avocet.seven (by decide) h a b
      omega
  by_cases f : C L 0=2
  · have b : C L 1=0 := by
      by_cases y : C L 1=2
      · have := Avocet.two_two h f y; omega
      by_cases y : C L 1=4
      · have := Avocet.two_four (by decide) h f y; omega
      omega
    have := (Skylark.six h f b).1
    right; right; right; refine ⟨f,b,?_⟩
    have c : C L 2=12 ∨ C L 2=14 := by omega
    rcases c with c|c
    · have y : C L 3=20 ∨ C L 3=22 := by omega
      rcases y with y|y <;> omega
    · have y : C L 3=15 := by omega
      omega
  have g : C L 0=4 := by omega
  have b : C L 1=1 := by omega
  have := Avocet.four_one h g b
  omega

theorem low_iff {L : List (Box 6)} (h : Double L) :
    rate L < 182 ↔ rare L := by
  refine ⟨classify h,fun w => ?_⟩
  unfold rare Fifteen at w
  unfold rate; omega

theorem low_floor {L : List (Box 6)} (h : Double L) : 178 ≤ rate L := by
  by_cases k : rate L < 182
  · have w := classify h k
    unfold rare Fifteen at w
    unfold rate; omega
  omega

end Ternary.Dunlin
