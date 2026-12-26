import Ternary.JackdawRich

/-! The strict bound with arbitrary arrows to lower blocks. -/
namespace Ternary.Jackdaw
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}

theorem stable_d (d : Nat) : Stable d := by
  induction d with
  | zero =>
    intro A M p _ h
    exact at_zero.basic _ _ p (fun i => Fin.elim0 i) 0 (by decide) (fills_zero h)
  | succ d ih => exact raise_ranked ih

/-- The rank hypothesis concerns only rich coordinates. Arrows
among different ranks need not vanish. -/
theorem filled (p : FlareCut.Balanced A) (s : Ranked A) (h : Fills A M) :
    2^d+live A ≤ A.length+M.length :=
  stable_d d _ _ p s h

theorem mixed (h : Mixed A M) (s : Ranked A) :
    2^d+live A ≤ A.length+M.length :=
  filled (fun x => by have := h x;omega) s (Quartz.fills h)

theorem strict (h : Double A) (s : Ranked A) : 2^d < A.length := by
  have y : Mixed A [] := by intro x;rw [h x];rfl
  have t := mixed y s
  unfold live at t
  simp only [List.length_nil] at t
  have := Nat.two_pow_pos d
  split at t <;> omega

def Three (A : List (Box d)) :=
  ∀ i j k l, Rich A i → Rich A j → Rich A k → Rich A l →
    i≠j → i≠k → j≠k → l=i ∨ l=j ∨ l=k

theorem three_rich (p : FlareCut.Balanced A) (h : Fills A M) (t : Three A) :
    2^d+live A ≤ A.length+M.length := by
  apply filled p _ h
  exact ⟨fun _ => 0,fun _ _ _ _ _ => Nat.le_refl _,
    fun i j k l a b c e _ _ _ => t i j k l a b c e⟩

end Ternary.Jackdaw
