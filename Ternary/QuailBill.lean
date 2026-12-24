import Ternary.AvocetEven
import Ternary.IbisShape

/-! An even-dimensional price in which the two-point sections pay an extra twelve. -/
namespace Ternary.Quail
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s i j k : Fin d} {o : Fin d → Z}
variable {n : Nat} {A : List (Box (n+1))}

def fee (L : List (Box d)) :=
  (2*d-1)*(3*C L 0 + 2*C L 1) + 12*C L 2

private theorem fourteen (hd : 6 ≤ d) (h : Double L)
    (w : 3*C L 0 + 2*C L 1 = 14) : d ≤ C L 2 + 2 := by
  have := low_mod h
  rcases (show C L 0 = 0 ∨ C L 0 = 2 ∨ C L 0 = 4 by omega) with a|a|a
  · exact Avocet.seven (by omega) h a (by omega)
  · have := Avocet.two_four (by omega) h a (by omega); omega
  · have := Avocet.four_one h a (by omega); omega

theorem even_fee (hd : 6 ≤ d) (ev : d%2=0) (h : Double L) :
    18*(2*d-1) ≤ fee L := by
  unfold fee
  rcases bands h with ⟨a,b⟩|⟨a,b⟩|q
  · have := Avocet.next_star h ev a b
    rw [a,b]; omega
  · have := (shifted_square h a b).1
    rw [a,b]; omega
  rcases q with r|⟨r,p,q⟩|⟨r,p,q⟩|⟨r,p,q⟩
  · have := Nat.mul_le_mul_left (2*d-1) r
    rw [Nat.mul_comm _ 18] at this; omega
  · rw [r]; omega
  all_goals rw [r]; have := fourteen hd h r; omega

theorem free_eq (hd : 6 ≤ d) (h : Double L) (a : C L 0 = 0)
    (e : fee L = 18*(2*d-1)) :
    C L 1 = 3 ∨ C L 1 = 9 ∧ C L 2 = 0 := by
  unfold fee at e
  rcases bands h with ⟨_,b⟩|⟨u,_⟩|q
  · exact .inl b
  · omega
  rcases q with r|⟨r,p,q⟩|⟨r,p,q⟩|⟨r,p,q⟩
  · by_cases g : 19 ≤ 3*C L 0 + 2*C L 1
    · have := Nat.mul_le_mul_left (2*d-1) g; omega
    rw [show 3*C L 0 + 2*C L 1 = 18 by omega] at e; omega
  · rw [r] at e; omega
  all_goals rw [r] at e; have := fourteen hd h r; omega

theorem paid_fee (hd : 6 ≤ d) (ev : d%2=0) (h : Double L) (a : C L 0 = 2) :
    18*(2*d-1) + 12 ≤ fee L ∧
      (fee L = 18*(2*d-1) + 12 → C L 1 ≤ 6) := by
  unfold fee
  have r := low_mod h
  by_cases g : 7 ≤ C L 1
  · have := Nat.mul_le_mul_left (2*d-1) (show 20 ≤ 3*C L 0 + 2*C L 1 by omega)
    omega
  rcases (show C L 1=0 ∨ C L 1=2 ∨ C L 1=4 ∨ C L 1=6 by omega) with b|b|b|b
  · have := (shifted_square h a b).1
    rw [a,b]; omega
  · have := Avocet.two_two h a b
    rw [a,b]; omega
  · have := Avocet.two_four (by omega) h a b
    rw [a,b]; omega
  · have q := Hazel.mod32 h
    have p := parity3 d
    rw [a,b] at q ⊢
    rw [ite_eq_left ev] at p
    omega

end Ternary.Quail
