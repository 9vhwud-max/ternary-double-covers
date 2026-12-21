import Ternary.CometBuildDecay

namespace Ternary.CometBuild
open Cycle
set_option maxHeartbeats 2800000

private theorem improve {h y u p v e : Nat} (pos : 0 < h)
    (z : (h+4)*y + v*p = p*u+(h+4)*v*e)
    (start : h*e ≤ p) (endp : 2*(h+2)*v ≤ h*u) :
    (h+2)*y ≤ p*u := by
  have a := Nat.mul_le_mul_left ((h+2)*(h+4)*v) start
  have b := Nat.mul_le_mul_left (2*p) endp
  have c := congrArg (fun w => h*(h+2)*w) z
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos pos (by omega : 0<h+4))
  grind

theorem dyadic {k : Nat} (lo : 2 ≤ k) :
    ∃ e, Schedule (2^k) e ∧ (2*k-3)*e ≤ 2^(2^k) := by
  induction k with
  | zero => contradiction
  | succ k ih =>
    by_cases low : k+1 ≤ 6
    · exact small lo low
    have kp : 6 ≤ k := by omega
    let c := (masks (k+1)).length
    let h := 2*k-3
    have eq : h+4 = 2*k+1 := by unfold h;omega
    have t : 2*k+1+c=2^(k+1) := by
      have := len_masks (k+1) (Nat.succ_pos k)
      unfold c;omega
    obtain ⟨e,S,l⟩ := ih (by omega)
    obtain ⟨y,w,z⟩ := repeatStep S (Nat.succ_pos k) (rfl : c = _) t (steps k)
    rw [←eq] at z
    have q := contraction kp t
    rw [show 2*k-1=h+2 by unfold h;omega] at q
    have b := improve (h:=h) (by unfold h;omega) z l q
    let r := 2^k-(k+1)*steps k
    have f : r+(2^k+(k+1)*steps k)=2^(k+1) := by
      have := capacity k
      unfold r;rw [Nat.pow_succ];omega
    have pad := w.pad r
    rw [f] at pad
    refine ⟨_,pad,?_⟩
    have s := Nat.mul_le_mul_left (2^r) b
    rw [Nat.mul_left_comm,←Nat.pow_mul,←Nat.pow_add,←Nat.pow_add,f] at s
    rw [show 2*(k+1)-3=h+2 by unfold h;omega]
    exact s

theorem build {d k : Nat} (lo : 2 ≤ k) (hi : 2^k ≤ d) :
    ∃ e, Schedule d e ∧ (2*k-3)*e ≤ 2^d := by
  obtain ⟨r,er⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm] at er
  obtain ⟨e,w,l⟩ := dyadic lo
  have s := w.pad r
  have m := Nat.mul_le_mul_left (2^r) l
  rw [Nat.mul_left_comm, ←Nat.pow_add,←er] at m
  rw [←er] at s
  exact ⟨_,s,m⟩

/-- No component, dimension cutoff or structural hypothesis.
The denominator loses only an additive constant in the dyadic exponent. -/
theorem upper {d k : Nat} (lo : 2 ≤ k) (hi : 2^k ≤ d) :
    ∃ L : List (Box d), Double L ∧ (2*k-3)*L.length ≤ (2*k-2)*2^d := by
  obtain ⟨e,w,l⟩ := build lo hi
  obtain ⟨L,h,hl⟩ := w.sound
  refine ⟨L,h,?_⟩
  rw [hl,Nat.mul_add,show 2*k-2=(2*k-3)+1 by omega,Nat.succ_mul (2*k-3)]
  exact Nat.add_le_add_left l _

end Ternary.CometBuild
