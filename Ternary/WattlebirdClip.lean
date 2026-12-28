import Ternary.GooseLists

/-! Saturating each projected contribution at the largest pair demand. -/
namespace Ternary.Wattlebird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Wagtail Ibis

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {f : Fin d → Fin d}

/-- The maximum demand of one gap is eight. -/
noncomputable def clipped (L : List (Box d)) (s : Fin d) (o : Fin d → Z)
    (i j k : Fin d) := min 8 (offer L s o i j k)

theorem bounded_sum {a : Nat} (g : Fin d → Nat) (h : a≤sumI g) (v : a≤8) :
    a≤sumI (fun j => min 8 (g j)) := by
  by_cases p : ∃ j, 8≤g j
  · obtain ⟨j,t⟩ := p
    have r := sumI_ge (fun j => min 8 (g j)) j
    omega
  have e (j : Fin d) : min 8 (g j)=g j := by
    have n : ¬ 8≤g j := fun w => p ⟨j,w⟩
    omega
  simp only [e]
  exact h

theorem honor (H : Hub L s o) :
    plane (want s) ≤ plane (seen L s) + sumT (clipped L s o) := by
  have g (i k : Fin d) : want s i k ≤ seen L s i k + sumI (fun j => clipped L s o i j k) := by
    by_cases e : i=k
    · simp [want,e]
    unfold seen; split
    · next q =>
      rw [Nat.zero_add]
      exact bounded_sum _ (gap_paid H e q) (by unfold want; grind)
    omega
  have u : plane (want s) ≤ plane (fun i k => seen L s i k + sumI (fun j => clipped L s o i j k)) :=
    sumI_mono (fun i => sumI_mono (g i))
  rw [plane_sum] at u
  have z : plane (fun i k => sumI (fun j => clipped L s o i j k)) = sumT (clipped L s o) :=
    (turnT (clipped L s o)).symm
  rwa [z] at u

end Ternary.Wattlebird
