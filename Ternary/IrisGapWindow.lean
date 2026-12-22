import Ternary.IrisGapTail

/-! Multiplying the parity transport by a clipped linear function of the stars. -/
namespace Ternary.IrisGap
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode HaloClip
set_option maxHeartbeats 3000000
variable {d : Nat} {A M : List (Box (d+3))}

def F (d s : Nat) := 2*s-d

private theorem square (d s : Nat) :
    4*d*(18*s) ≤ 4*d*(10*d)+81*(F d s*F d s) := by
  have a : 4*d*(9*F d s) ≤ 4*d*d+81*(F d s*F d s) := by
    rcases Nat.le_total (2*d) (9*F d s) with l|l
    · obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le l
      have := congrArg (fun v => v*v) e
      have := congrArg (fun v => d*v) e
      grind
    obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le l
    have := congrArg (fun v => v*v) e
    have := congrArg (fun v => (9*F d s)*v) e
    grind
  have := Nat.mul_le_mul_left d (show 2*s ≤ d+F d s by unfold F;omega)
  grind

private theorem base (d s q : Nat) (le : s ≤ d) :
    576*d*s + (20*d*d)*q ≤ 72*d*(s*q)+160*d*d+(20*d*d)*err q +
      81*((F d s*F d s)*(q%2))+(24*d*d)*rare d s := by
  have a := Nat.mul_le_mul_left d le
  have b := square d s
  by_cases l : q < 9
  · rcases (show q=0∨q=1∨q=2∨q=3∨q=4∨q=5∨q=6∨q=7∨q=8 by omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | grind [err] | skip
    unfold rare
    split
    · grind [err]
    · next v =>
        have := Nat.mul_le_mul_left d (Nat.le_of_not_gt v)
        rw [show err 6=4 by rfl]
        grind
  have := Nat.mul_le_mul_left (s*d) (show 8 ≤ q by omega)
  have t : q ≤ err q + 8 := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 9 ≤ q by omega)
    simp only [err,Nat.add_mul,Nat.mul_add]
    omega
  have := Nat.mul_le_mul_left (d*d) t
  grind

private theorem clip (d s : Nat) (le : s ≤ d) :
    F d s*F d s+(d-s)*F d (s+1) ≤ s*F d s+2*d := by
  have := Nat.mul_le_mul_left (d-s) (show F d (s+1) ≤ F d s+2 by unfold F;omega)
  have := congrArg (fun v => v * F d s) (Nat.sub_add_cancel le)
  by_cases e : d ≤ 2*s
  · have := congrArg (fun t => t*F d s) (show F d s+d=2*s by unfold F;omega)
    grind
  rw [show F d s=0 by unfold F;omega] at *
  grind

theorem localCost (d s q : Nat) (le : s ≤ d) :
    576*d*s + (20*d*d)*q + 81*((d-s)*(F d (s+1)*(q%2))) ≤
      72*d*(s*q)+160*d*d+(20*d*d+162*d)*err q +
      81*(s*(F d s*(q%2)))+(24*d*d)*rare d s := by
  have t := base d s q le
  have := Nat.mul_le_mul_right (q%2) (clip d s le)
  have := Nat.mul_le_mul_left d (elementary q).2.1
  grind

end Ternary.IrisGap
