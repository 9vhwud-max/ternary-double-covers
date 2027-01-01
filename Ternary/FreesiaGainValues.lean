import Ternary.FreesiaExactCap

/-! The first exponents are explicit without evaluating the huge palette cost. -/
namespace Ternary.FreesiaGain
open Cycle Lift
set_option maxHeartbeats 17510000
set_option maxRecDepth 17516

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs FreesiaScale
variable {L : List (Box d)} {c : Window d}
open FreesiaRank FreesiaSupply FreesiaSlice
variable {M W H B U F E T Z p : Nat}
open FreesiaTrim
open FreesiaDemand
open FreesiaBound
open FreesiaIndex
open FreesiaLimit
open FreesiaExact
theorem by_rank {r q : Nat} (e : rank r 2=q) : exponent r=r*q :=
  congrArg (r*·) e

theorem powers : exponent 2=20 ∧ exponent 3=1752346656870 :=
  ⟨by_rank FreesiaCube.first_values.2.1,by_rank FreesiaCube.first_values.2.2⟩

theorem weights : FreesiaIndex.weight 2=8 ∧ FreesiaIndex.weight 3=24 := by
  decide

end Ternary.FreesiaGain
