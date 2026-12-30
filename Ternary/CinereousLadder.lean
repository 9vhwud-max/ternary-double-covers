import Ternary.MeadowpipitAdvance

/-! Keeping all prices through a seven-step change of scale. -/
namespace Ternary.Cinereous
open Cycle Lift
set_option maxHeartbeats 6510000
set_option maxRecDepth 6516

open Meadowpipit

/-- Hold all seven intermediate guarantees, not only the endpoint. -/
structure Stages (K : Nat) : Prop where
  a : After K 1379 90
  b : After K 1970 79
  c : After K 2561 70
  d : After K 3152 63
  e : After K 3743 57
  f : After K 4334 52
  g : After K 4925 48
  last : After K 5516 45

theorem seven {j K : Nat} (k : K = 2^(j+1)) (a : After K 1379 90) :
    Stages K := by
  have b : After K 1970 79 := advance k (by decide) (by decide) a
  have c : After K 2561 70 := advance k (by decide) (by decide) b
  have d : After K 3152 63 := advance k (by decide) (by decide) c
  have e : After K 3743 57 := advance k (by decide) (by decide) d
  have f : After K 4334 52 := advance k (by decide) (by decide) e
  have g : After K 4925 48 := advance k (by decide) (by decide) f
  have l : After K 5516 45 := advance k (by decide) (by decide) g
  exact ⟨a,b,c,d,e,f,g,l⟩

theorem stages (j : Nat) : Stages (2^(j+1)) := by
  induction j with
  | zero => exact seven (j:=0) rfl base
  | succ j ih =>
    apply seven (j:=j+1) rfl
    rw [Nat.pow_succ,Nat.mul_comm]
    exact shift ih.last

end Ternary.Cinereous
