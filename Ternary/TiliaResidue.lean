import Ternary.TiliaPeak

/-! A seven-periodic refinement and the least dimension attaining each corrected price. -/
namespace Ternary.Tilia
open Lower Chart FiberPair Junco
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {j k d m n t u x y : Nat}

def fine : Nat → Nat
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 12
  | 4 => 9
  | 5 => 13
  | _ => 10

def width : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 | 4 => 3
  | _ => 4

def fee (x : Nat) := fine (x%7)
def need (x : Nat) := 4*(x/7) + width (x%7)

theorem fee_max (x : Nat) : fee x ≤ 13 := by
  have e : ∀ i : Fin 7, fine i.val ≤ 13 := by decide +kernel
  exact e ⟨x%7,by omega⟩

theorem fee_sum (x y : Nat) : fee (x+y) ≤ fee x + fee y ∧
    (fee (x+y) = fee x + fee y → need (x+y) ≤ need x + need y) := by
  have e : ∀ i j : Fin 7, fine ((i.val+j.val)%7) ≤ fine i.val + fine j.val ∧
      (fine ((i.val+j.val)%7) = fine i.val + fine j.val →
       i.val+j.val < 7 ∧ width ((i.val+j.val)%7) ≤ width i.val + width j.val) := by
    decide +kernel
  have w := e ⟨x%7,by omega⟩ ⟨y%7,by omega⟩
  dsimp only at w
  rw [←Nat.add_mod] at w
  unfold fee need
  refine ⟨w.1,fun a => ?_⟩
  have := w.2 a;omega

def Rate (d m t : Nat) := 28*t + (36 + fee (m-2))*2^d = 18*m*2^d

def RateBound (d m t : Nat) :=
  28*t + (36 + fee (m-2))*2^d ≤ 18*m*2^d ∧ (Rate d m t → need (m-2) ≤ d)

theorem baseRate (h : 3 ≤ d) (e : t+2*d = d*2^d) : RateBound d (2*d) t := by
  by_cases n : 7 ≤ d
  · have a := Nat.mul_le_mul_right (2^d) (fee_max (2*d-2))
    have b := Nat.mul_le_mul_right (2^d) n
    have c : 28*t + (36 + fee (2*d-2))*2^d < 18*(2*d)*2^d := by
      rw [Nat.add_mul,Nat.mul_assoc 18,Nat.mul_assoc 2]
      omega
    exact ⟨Nat.le_of_lt c,fun r => False.elim (Nat.ne_of_lt c r)⟩
  · rcases (show d=3 ∨ d=4 ∨ d=5 ∨ d=6 by omega) with rfl|rfl|rfl|rfl <;>
      simp [RateBound,Rate,fee,need,fine,width] at * <;> omega

end Ternary.Tilia
