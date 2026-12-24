import Ternary.AvocetPrice

/-! An even-dimensional change of coefficient, before the next lift. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem next_star (h : Double L) (ev : d%2 = 0) (a : C L 0 = 0) (b : C L 1 = 3) :
    2*d ≤ C L 2 + 1 := by
  obtain ⟨s,u,v⟩ := star h a b
  have m := (matching_bound h a u v).1
  have q := Hazel.mod32 h
  have p := parity3 d
  rw [a,b] at q
  rw [ite_eq_left ev] at p
  omega

theorem even_price (hd : 6 ≤ d) (ev : d%2 = 0) (h : Double L) :
    18*d ≤ 3*d*C L 0 + (2*d+2)*C L 1 + 6*C L 2 := by
  have t (a b c : Nat) :
      3*d*a + (2*d+2)*b + 6*c = (3*a+2*b)*d + 2*b + 6*c := by grind
  rw [t]
  rcases bands h with ⟨a,b⟩|⟨a,b⟩|q
  · have := next_star h ev a b
    rw [a,b]; omega
  · have := (shifted_square h a b).1
    rw [a,b]; omega
  rcases q with r|⟨r,p,q⟩|⟨r,p,q⟩|⟨r,p,q⟩
  · have := Nat.mul_le_mul_right d r; omega
  · rw [r]; omega
  · rw [r]
    have := two_four (by omega) h
    by_cases e : C L 0 = 2
    · have := this e (by omega); omega
    have := low_mod h
    omega
  · rw [r]; omega

theorem eight {B : List (Box 8)} (h : Double B) :
    24 ≤ 4*C B 0 + 3*C B 1 + C B 2 := by
  have := even_price (by decide) (by decide) h
  omega

theorem lifted {B : List (Box 9)} (h : Double B) :
    648 ≤ 36*C B 0 + 32*C B 1 + 19*C B 2 + 6*C B 3 := by
  have p := lift_four (d:=8) (a:=4) (b:=3) (c:=1) (t:=0) (m:=24)
    h (fun L h => by have := eight h; omega)
  omega

end Ternary.Avocet
