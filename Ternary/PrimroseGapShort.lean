import Ternary.PrimroseGapInverse

/-! Force a relation shorter than a given threshold. -/
namespace Ternary.PrimroseGap
open Cycle Lift
set_option maxHeartbeats 23430000
set_option maxRecDepth 23436

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
open PrimroseCube
open PrimroseWeight
open PrimroseBound
open PrimroseCeiling
open PrimroseTight
open PrimroseGuard
open PrimroseCancel
open PrimrosePartial
open PrimroseTotal
open PrimroseBlock
open PrimroseCover
theorem short (h : Double (U++V)) (e : Synced U V)
    (w : 2^d < 2^k*(2*2^d-(U++V).length)) :
    ∃ p R, (p::R).Sublist (readout d) ∧ R.length+1<k ∧
      Fair V R ∧ (∀ x∈V, p x=code R x) := by
  have l : (U++V).length < 2*2^d := by
    apply Nat.lt_of_not_ge
    intro v
    rw [Nat.sub_eq_zero_of_le v,Nat.mul_zero] at w
    omega
  obtain ⟨_,p,R,t,f,g,_,v⟩ := inverse h e l
  refine ⟨p,R,t,?_,f,g⟩
  apply Nat.lt_of_not_ge
  intro z
  exact Nat.not_le_of_gt w (Nat.le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) z)) v)

end Ternary.PrimroseGap
