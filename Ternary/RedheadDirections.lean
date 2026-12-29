import Ternary.RedheadKeys

/-! On a mixed edge one end marks at least twice as often as both ends together. -/
namespace Ternary.Redhead
open Lower Chart
set_option maxHeartbeats 4370000
set_option maxRecDepth 4376

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
theorem weak_col (s t : Side) : quad (both s t)≤quad (first s t) := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem save_col (s t : Side) (a : isPair s≠isPair t) :
    2*quad (both s t)≤quad (first s t) ∨ 2*quad (both s t)≤quad (first t s) := by
  revert a
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem shift (s t : Side) (b c : Box d)
    (u : 2*quad (both s t)≤quad (first s t) ∨ 2*joined b c≤headcount b c) :
    2*joined (d:=d+1) (s,b) (t,c)≤headcount (d:=d+1) (s,b) (t,c) := by
  obtain ⟨e,g,_⟩ := recurrent s t b c
  rw [e,g]
  rcases u with h|h
  · rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul h (paired b c)
  rw [Nat.mul_left_comm]
  exact Nat.mul_le_mul (weak_col s t) h

theorem direction (v : MixedAxis b c) :
    2*joined b c≤headcount b c ∨ 2*joined c b≤headcount c b := by
  induction d with
  | zero => exact False.elim v
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    obtain ⟨t,c⟩ := c
    rw [MixedAxis] at v
    rcases v with u|u
    · rcases save_col s t u with h|h
      · exact .inl (shift s t _ _ (.inl h))
      have e : quad (both s t)=quad (both t s) := by
        clear u h
        cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel
      rw [e] at h
      exact .inr (shift t s _ _ (.inl h))
    exact (ih u).imp (fun h => shift s t _ _ (.inr h)) (fun h => shift t s _ _ (.inr h))

end Ternary.Redhead
