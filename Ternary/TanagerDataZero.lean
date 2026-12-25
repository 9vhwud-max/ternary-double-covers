import Ternary.TanagerLast

/-! Applying the joint tariff at zero points. -/
namespace Ternary.Tanager
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul cut_ge mod32)
variable {A : List (Box 6)} {L : List (Box 7)} {M : List (Box 8)}

abbrev index (L : List (Box 7)) := 5*C L 3+2*C L 4

theorem data (h : Double L) : Data (C L 0) (C L 1) (C L 2) (C L 3) (index L) := by
  have := mod32 h
  have := (edge7 h).1
  have := near h; have := low7 h; have := price7 h
  unfold budget at *
  unfold index
  constructor <;> omega

theorem noPoints (h : Double L) (a : C L 0=0) :
    Paid 0 (C L 1) (C L 2) (C L 3) (index L) := by
  have d := data h; rw [a] at d
  have x := d.ab; have := Hazel.base_price h
  have y : C L 1=3 ∨ C L 1=5 ∨ C L 1=7 ∨ C L 1=9 ∨ 11≤C L 1 := by omega
  rcases y with b|b|b|b|b
  · rw [b] at d ⊢
    have := Hazel.pair_price (by decide) h
    have r := Nuthatch.small (by decide) h a b
    refine zeroAt3 d (by omega) (by omega) (fun c => ?_) (fun c => ?_)
    · have := Ibis.seven h a b c; omega
    · have l := Magpie.odd_bound (by decide) (by decide) h a b (.inl c)
      rw [ite_eq_left ⟨rfl,c⟩] at l; omega
  · rw [b] at d ⊢
    have := five_lines h a b
    refine zeroAt5 d (by omega) (fun c => ?_)
    have r := (edge7 h).2.1 a b c
    unfold budget at r; omega
  · rw [b] at d ⊢
    have := pair7 h
    exact zeroAt7 d (by omega)
  · rw [b] at d ⊢
    exact zeroAt9 d
  · apply d.safe <;> omega

end Ternary.Tanager
