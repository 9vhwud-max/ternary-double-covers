import Ternary.FlarePick

/-! A local stability certificate for the two-double prefix count. -/
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+3))}

def only (b : Box (d+3)) := if singles (first b) (second b) (third b)=1 then 1 else 0
def two (M : List (Box (d+3))) (x : Window d) :=
  total M (fun b => only b * (tailVol x b % 2))
def qty (A M : List (Box (d+3))) (x : Window d) := data x A + marked M (tailVol x)
def gap (A M : List (Box (d+3))) (x : Window d) :=
  3*qty A M x + 2*tax M first second third (tailVol x) - 45

private theorem sizes (s : Side) : size s = 1 ∨ size s = 2 := by
  cases s with
  | one a | omitOne a => revert a;decide

theorem splitCost (M : List (Box (d+3))) (x : Window d) :
    two M x + planeSum M first second third (tailVol x) = tax M first second third (tailVol x) ∧
    left M first second third (tailVol x) ≤ marked M (tailVol x) ∧
    planeSum M first second third (tailVol x)%2 = planeBill M first second third (tailVol x)%2 := by
  induction M with
  | nil => exact ⟨rfl,Nat.le_refl _,rfl⟩
  | cons b M ih =>
    simp only [two,planeSum,tax,planeBill,left,marked,total_cons] at *
    rcases sizes (first b) with u|u <;> rcases sizes (second b) with v|v <;>
      rcases sizes (third b) with w|w <;> simp [r,only,cheap,singles,u,v,w] at * <;> omega

theorem band (h : Mixed A M) (p : Pairs A) (x : Window d) :
    45 + gap A M x = 3*qty A M x + 2*tax M first second third (tailVol x) ∧
    27 ≤ 3*qty A M x + 2*two M x + gap A M x ∧
    2*two M x ≤ 6 + gap A M x := by
  have a : wide A first := fun b n => (p b n).1
  have b : wide A second := fun b n => (p b n).2.1
  have c : wide A third := fun b n => (p b n).2.2
  have h0 := rows h x
  have g := combined a b c h0
  have f := splitCost M x
  have t := toll M first second third (tailVol x)
  have u1 := (prices a b c h0).1
  have v1 := (prices b c a (turn h0)).1
  have w1 := (prices c a b (turn (turn h0))).1
  have q := bands a b c h0
  have odd : planeBill M first second third (tailVol x) % 2 = 1 := by
    rw [←(sums M first second third (tailVol x)).2]
    have w (j : I) := (shadowMod M first second third (tailVol x) j).symm.trans (lines a c h0 j).1
    have := w 0;have := w 1;have := w 2
    unfold tri;omega
  have qa := cheapLayer a b c h0
  have qb := cheapLayer b c a (turn h0)
  have qc := cheapLayer c a b (turn (turn h0))
  unfold gap qty data
  unfold planeSum lineSum at t
  unfold planeSum at f
  by_cases k : marked A (tailVol x) ≤ 3
  · have := opposite a b c h0 k
    have := opposite b c a (turn h0) k
    have := opposite c a b (turn (turn h0)) k
    omega
  omega

end Ternary.GaleTie
