import Ternary.AmberwingLabels

/-! Sufficient conditions for a monochromatic point. -/
namespace Ternary.Amberwing
open Cycle Lift
set_option maxHeartbeats 6560000
set_option maxRecDepth 6566

open Rustywing
variable {d : Nat} {b : Tile}

theorem tip_hit (i : Hue) (s : Side) :
    tri (fun x => tip i x * s.hit x) = s.hit i := by
  cases s with
  | one j | omitOne j => revert i j; decide

theorem corner {a : Hue} (v : ∀ s ∈ b, s.hit a = 1) :
    product (tip a) b = 1 := by
  induction b with
  | nil => rfl
  | cons s b ih =>
    rw [product,tip_hit,v s (by simp),ih (fun t h => v t (List.mem_cons_of_mem _ h))]

theorem tip_credit {a : Hue} (v : ∀ s∈b, s.hit a=1) : 1 ≤ corners b := by
  have k := corner v
  simp only [corners,tri]
  rcases hues a with rfl|rfl|rfl <;> omega

theorem from_census (a : Hue) (s : tri (ones b) = ones b a)
    (m : pairs b a = 0) : 1 ≤ corners b := by
  apply tip_credit (a:=a)
  intro t h
  cases t with
  | one i =>
    have p : 0 < ones b i := List.count_pos_iff.mpr h
    have e : i=a := by
      unfold tri at s
      rcases hues i with rfl|rfl|rfl <;> rcases hues a with rfl|rfl|rfl <;> first | rfl | omega
    simp [Side.hit,e]
  | omitOne j =>
    have p : 0 < pairs b j := List.count_pos_iff.mpr h
    have e : a≠j := fun u => Nat.ne_of_gt p (u ▸ m)
    simp [Side.hit,e]

theorem tip_constant (s : Side) (d : Nat) (a : Hue) :
    product (tip a) (List.replicate d s) = s.hit a ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [List.replicate_succ,product,tip_hit,ih,Nat.pow_succ,Nat.mul_comm]

end Ternary.Amberwing
