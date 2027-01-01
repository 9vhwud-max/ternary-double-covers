import Ternary.SereinOrthStart

/-! Iterating the choice until all rows are fixed. -/
namespace Ternary.SereinOrth
open Cycle Lift
set_option maxHeartbeats 11350000
set_option maxRecDepth 11356

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {r : Nat}
open SereinEntry (Linear Free Iso Orth Frame)
variable {U : G k → V (n+1)} {P : V (n+1) → G n}
open SereinTail (Probe Good)
open SereinDual (Hit)
open SereinCount (Allowed Keep mass kept lost)
open SereinAverage (adv)
open SereinBalance (gain room)
open SereinClean (Family Valid rating)
theorem finish {F : Family n} (q : Valid F) (h : k+r=n) (t : Frame U)
    (a : Rows (n+1) U) :
    ∃ W : G n → V (n+1), Rows (n+1) W ∧ Frame W ∧
      prod gain r*rating F U≤prod room r*rating F W := by
  induction r generalizing k with
  | zero =>
    have e : k=n := h
    subst k
    exact ⟨U,a,t,Nat.le_refl _⟩
  | succ j ih =>
    obtain ⟨v,b,c⟩ := SereinClean.pick q t h
    obtain ⟨W,d,e,f⟩ := ih (k:=k+1) (by omega) (SereinAverage.frame t b) (.more v a)
    refine ⟨W,d,e,?_⟩
    rw [prod,prod]
    calc
      _ = prod gain j*(gain (j+1)*rating F U) := by ac_rfl
      _ ≤ prod gain j*(room (j+1)*rating F (adv U v)) := Nat.mul_le_mul_left _ c
      _ = room (j+1)*(prod gain j*rating F (adv U v)) := by ac_rfl
      _ ≤ room (j+1)*(prod room j*rating F W) := Nat.mul_le_mul_left _ f
      _ = _ := by ac_rfl

theorem construct {F : Family n} (q : Valid F) :
    ∃ W : G n → V (n+1), Rows (n+1) W ∧ Frame W ∧
      prod gain n*((n+1)*3^n)≤prod room n*rating F W := by
  rw [←perfect F]
  exact finish q (Nat.zero_add _) (initial _) .start

end Ternary.SereinOrth
