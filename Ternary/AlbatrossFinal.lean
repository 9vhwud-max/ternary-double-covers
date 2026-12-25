import Ternary.AlbatrossEliminate
import Ternary.AlbatrossSixteenE

/-! A strict five-dimensional gap and two further six-dimensional exclusions. -/
namespace Ternary.Albatross
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Sora (Hub)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
open Zinc (Keeps Five)
variable {L : List (Box 5)} {s i j k l : Fin 5} {o : Fin 5 → Z}
theorem rank_gap (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    56≤3*C L 2+2*C L 3 := by
  obtain ⟨s,y,r⟩ := Joint.star h a b
  obtain ⟨o,H⟩ := Sora.getHub h a b y r
  have forbid {c t : Nat} (m : c≤16) (x : C L 2=c) (z : C L 3=t)
      (u : Safe 0 17000 c t) : False := by
    obtain ⟨i,j,k,l,fr,v⟩ := output H m x z u
    exact eliminate H fr v
  have := (Merlin.three_lines h a b).1
  have := Zinc.rank_gap h a b
  have := Xylem.vol5 h
  apply Nat.le_of_not_gt
  intro low
  by_cases x : C L 2=8
  · have := Spruce.sixteen h a b x; omega
  by_cases y : C L 2=10
  · have := Merlin.at_ten h a b y; omega
  rcases (show C L 2=12 ∨ C L 2=14 ∨ C L 2=16 by omega) with z|z|z
  · exact forbid (by decide) z (by omega) safe12
  · exact forbid (by decide) z (by omega) safe14
  · exact forbid (by decide) z (by omega) safe16

theorem weight (h : Double L) (a : C L 0=0) (b : C L 1=3) :
    47≤L.length+C L 5 := by
  have := rank_gap h a b
  have u := Skylark.weight_scale h
  unfold Skylark.low Skylark.weight at u
  omega

theorem five (h : Double L) :
    290≤35*C L 0+22*C L 1+12*C L 2+8*C L 3 := by
  have g := Skylark.top h
  have u := Skylark.weight_scale h
  unfold Skylark.low Skylark.weight at u
  have := Wren.low_parity h
  by_cases a : C L 0=0
  · have := Merlin.min_three h a
    by_cases b : C L 1=3
    · have := rank_gap h a b; omega
    omega
  omega

variable {A : List (Box 6)}

theorem six (h : Double A) :
    2610≤105*C A 0+90*C A 1+68*C A 2+48*C A 3+32*C A 4 := by
  have := Hazel.lift_four (d:=5) (a:=35) (b:=22) (c:=12) (t:=8) (m:=290) h
    (fun _ g => five g)
  omega

def TenRows (a b c t e : Nat) : Prop :=
  (a=0 ∧ b=3 ∧ (
    (c=11 ∧ t=22 ∧ (e=17 ∨ e=19)) ∨
    (c=13 ∧ t=17 ∧ e=21) ∨
    (c=15 ∧ t=12 ∧ e=25) ∨ (c=17 ∧ t=5 ∧ e=34))) ∨
  (a=0 ∧ b=5 ∧ (
    (c=8 ∧ ((t=19 ∧ e=25) ∨ (t=21 ∧ e=20))) ∨
    (c=10 ∧ t=14 ∧ e=29))) ∨
  (a=0 ∧ b=7 ∧ c=5 ∧ t=16 ∧ e=33) ∨
  (a=2 ∧ b=0 ∧ c=14 ∧ t=15 ∧ e=24)

theorem remaining (h : Double A) :
    Dunlin.rate A<182 ↔ TenRows (C A 0) (C A 1) (C A 2) (C A 3) (C A 4) := by
  rw [Ouzel.remaining h]
  have := six h
  unfold Ouzel.Twelve TenRows
  constructor
  · rintro (⟨a,b,p⟩|h)
    · refine Or.inl ⟨a,b,?_⟩
      rcases p with ⟨c,t|t⟩|⟨c,t|t⟩|k
      · exact Or.inl ⟨c,t⟩
      · omega
      · exact Or.inr (Or.inl ⟨c,t⟩)
      · omega
      · exact Or.inr (Or.inr k)
    · exact Or.inr h
  · rintro (⟨a,b,p⟩|h)
    · refine Or.inl ⟨a,b,?_⟩
      rcases p with ⟨c,t⟩|⟨c,t⟩|k
      · exact Or.inl ⟨c,Or.inl t⟩
      · exact Or.inr (Or.inl ⟨c,Or.inl t⟩)
      · exact Or.inr (Or.inr k)
    · exact Or.inr h

end Ternary.Albatross
