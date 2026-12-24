import Ternary.HazelTangent

/-! A single four-term tariff for every exact double cover in dimension at least five. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def P (d l : Nat) := red d l + 2*d*(d-1)
def Q (d l : Nat) := red d l + blue d l + 2*(d+4)*(d-1)
def quota (d l : Nat) := 72*d*(d-1) + 18*P d l

def Value (d l a b c t : Nat) :=
  3*P d l*a + 2*Q d l*b + 12*rate d l*c + 72*t

theorem outside (hd : 5 ≤ d) (h : Double L)
    (w : Bands d (C L 0) (C L 1) (C L 2)) (l : Nat) :
    quota d l ≤ Value d l (C L 0) (C L 1) (C L 2) (C L 3) := by
  have t := w.fund hd l
  have u := primitive hd h
  have r (a b c t : Nat) :
      Value d l a b c t =
      (6*d*(d-1)*a + (4*d+16)*(d-1)*b + (28*(d-1)+20)*c + 72*t)
      + ((3*a+2*b)*red d l + 2*b*blue d l + green d l*c) := by
    unfold Value P Q
    have y : 12*rate d l = 28*(d-1)+20 + green d l := by unfold rate green; omega
    rw [y]; grind
  rw [r,show quota d l = 108*d*(d-1) + 18*red d l by unfold quota P; grind]
  exact Nat.add_le_add u t

theorem twins_value {n l c t : Nat} (hd : 5 ≤ n)
    (w : 5*n*n + rate n l * (2*n) ≤ 6*t + rate n l * c + 10*n) :
    quota n l ≤ Value n l 2 0 c t := by
  cases n with
  | zero => omega
  | succ n =>
    have y : quota (n+1) l + 120*(n+1) =
        3*P (n+1) l * 2 + 12*(5*(n+1)*(n+1) + rate (n+1) l * (2*(n+1))) := by
      unfold quota P red rate
      rw [Nat.add_sub_cancel]; grind
    unfold Value
    rw [Nat.mul_assoc 12,Nat.mul_zero]; omega

theorem star_value {n l c t : Nat} (hd : 5 ≤ n)
    (w : 5*(n-1)*(n-1) + rate n l * (2*(n-1)) ≤ 6*t + rate n l * c) :
    quota n l ≤ Value n l 0 3 c t := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel] at w
    have y : quota (n+1) l =
        2*Q (n+1) l * 3 + 12*(5*n*n + rate (n+1) l * (2*n)) := by
      unfold quota P Q red rate blue
      rw [Nat.add_sub_cancel]; grind
    unfold Value
    rw [Nat.mul_assoc 12,Nat.mul_zero]; omega

theorem tariff (hd : 5 ≤ d) (h : Double L) {l : Nat} (ok : Admissible d l) :
    quota d l ≤ 3*P d l*C L 0 + 2*Q d l*C L 1 + 12*rate d l*C L 2 + 72*C L 3 := by
  rcases bands h with ⟨a,b⟩|⟨a,b⟩|w
  · rw [a,b]; exact star_value hd (star_tangent h a b ok)
  · rw [a,b]; exact twins_value hd (twin_tangent h a b l)
  · exact outside hd h w l

end Ternary.Hazel
