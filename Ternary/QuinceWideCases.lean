import Ternary.QuinceWideThin

/-! Where a nonzero premium must concentrate. -/
namespace Ternary.QuinceWide
open Cycle Lift
set_option maxHeartbeats 24350000
set_option maxRecDepth 24356

open Lower Chart
open Marshjay (Colors Bits cut grow area)
open Rainjay (alt)
variable {d n k p t : Nat} {e : Colors d} {u : Bits d}
variable {b : Box d} {L : List (Box d)} {s : Side} {v a : Fin 3}
variable {j o : Bool} {α : Type}
open PulsatillaMatch (width fuel pinned copies)
open PulsatillaOffset (cap)
open PulsatillaCredit (reservoir loss)
open QuinceVertex
open QuinceOrdinary
open QuinceCount
open QuinceTrace
open QuinceWeight
open QuinceMissing
open QuinceCopies
open QuincePair
open QuinceInclude
open QuinceCounts
open QuinceBalance
theorem cases_iff (k l : Nat) :
    0<excess k l ↔ k*l=0 ∧ 2≤k+l := by
  constructor
  · intro v
    constructor
    · apply Classical.byContradiction
      intro p
      simp [excess,p] at v
    apply Classical.byContradiction
    intro p
    have t := (thin (k:=k) (l:=l) (by omega)).1
    omega
  rintro ⟨u,v⟩
  have a : 2^1≤2^(k+l-1) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [excess,rate,u,↓reduceIte]
  omega

end Ternary.QuinceWide
