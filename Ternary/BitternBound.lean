import Ternary.BitternSeventeenD

/-! The strict five-dimensional weight for a repeated point; only seven rows remain below 182. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (honest Join actual outside inside price focus second_frame card1 card2)
open Zinc (Five Keeps)
open Finch (pairs5 triples5 edgeList faceList count12 count23)
variable {L : List (Box 5)} {A : List (Box 6)} {s i j k l : Fin 5}
theorem rank_gap (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    59≤3*C L 2+2*C L 3 := by
  obtain ⟨A,R⟩ := raise h a b
  have H := bare h a b
  have v := ((Petrel.paid h a).1 b).2
  have u := Skylark.weight_scale h
  unfold Petrel.gap Skylark.weight at v
  unfold Skylark.low Skylark.weight at u
  have := Skylark.top h
  have := Xylem.vol5 h
  apply Nat.le_of_not_gt; intro low
  rcases (show C L 2=13 ∨ C L 2=15 ∨ C L 2=17 by omega) with x|x|x
  · exact impossible H R (by decide) x (by omega) safe13
  · exact impossible H R (by decide) x (by omega) safe15
  · exact impossible H R (by decide) x (by omega) safe17

theorem weight (h : Double L) (a : C L 0=2) (b : C L 1=0) :
    47≤L.length+C L 5 := by
  have := rank_gap h a b
  have u := Skylark.weight_scale h
  unfold Skylark.low Skylark.weight at u
  omega

theorem five (h : Double L) :
    290≤27*C L 0+22*C L 1+12*C L 2+8*C L 3 := by
  have := Skylark.top h
  have u := Skylark.weight_scale h
  unfold Skylark.low Skylark.weight at u
  have := Wren.low_parity h
  by_cases a : C L 0=0
  · have := Albatross.five h; omega
  by_cases b : C L 1=0
  · by_cases r : C L 0=2
    · have := weight h r b; omega
    omega
  omega

theorem six (h : Double A) :
    2610≤81*C A 0+82*C A 1+68*C A 2+48*C A 3+32*C A 4 := by
  have := Hazel.lift_four (d:=5) (a:=27) (b:=22) (c:=12) (t:=8) (m:=290) h
    (fun _ g => five g)
  omega

def Seven (a b c t e : Nat) : Prop :=
  a=0 ∧ ((b=3 ∧ (
    (c=11 ∧ t=22 ∧ e=19) ∨ (c=13 ∧ t=17 ∧ e=21) ∨
    (c=15 ∧ t=12 ∧ e=25) ∨ (c=17 ∧ t=5 ∧ e=34))) ∨
    (b=5 ∧ ((c=8 ∧ t=19 ∧ e=25) ∨ (c=10 ∧ t=14 ∧ e=29))) ∨
    (b=7 ∧ c=5 ∧ t=16 ∧ e=33))

theorem remaining (h : Double A) :
    Dunlin.rate A<182 ↔ Seven (C A 0) (C A 1) (C A 2) (C A 3) (C A 4) := by
  constructor
  · intro w
    have u := (Albatross.remaining h).mp w
    have := six h
    unfold Albatross.TenRows at u; unfold Seven
    rcases u with ⟨a,b,r⟩|⟨a,b,r⟩|⟨a,b,r⟩|r
    · refine ⟨a,.inl ⟨b,?_⟩⟩
      rcases r with ⟨c,t,e⟩|s
      · exact .inl ⟨c,t,by omega⟩
      · exact .inr s
    · refine ⟨a,.inr (.inl ⟨b,?_⟩)⟩
      rcases r with ⟨c,t|t⟩|s
      · exact .inl ⟨c,t⟩
      · omega
      · exact .inr s
    · exact ⟨a,.inr (.inr ⟨b,r⟩)⟩
    · omega
  · unfold Seven Dunlin.rate; omega

theorem floor (h : Double A) : 180≤Dunlin.rate A := by
  by_cases g : Dunlin.rate A<182
  · have p := (remaining h).mp g
    unfold Seven at p; unfold Dunlin.rate; omega
  omega

theorem cheap (h : Double A) (r : Dunlin.rate A=180) :
    C A 0=0 ∧ ((C A 1=3 ∧ C A 2=13 ∧ C A 3=17 ∧ C A 4=21) ∨
      (C A 1=5 ∧ C A 2=8 ∧ C A 3=19 ∧ C A 4=25)) := by
  have p := (remaining h).mp (by omega)
  unfold Seven at p; unfold Dunlin.rate at r; omega

end Ternary.Bittern
