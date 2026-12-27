import Ternary.KiskadeeBridge

namespace Ternary.Kiskadee
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
open Plover Heron Pine Auk
variable {i j k : Fin d} {x y z : Ink}
open Eider
open Flamingo
open Gallinule
open Hornbill
open Skua

/-! An unrestricted asymptotic lower bound, in rational form. -/

section
variable {A B C E a p q : Nat}

def correction (A B C E a : Nat) :=
  Zosterops.correction (direct A a) (linear B C a) (residual C E a)

theorem residual_pos (hE : 0<E) (a C : Nat) : 0<residual C E a :=
  Nat.lt_of_lt_of_le (Nat.mul_pos hE (show 0<2*a+1 by omega)) (Nat.le_add_right _ _)

theorem local_finite (pr : Local A B C E) (hE : 0<E)
    (h : Double L) (ha : 1≤a) :
    12*direct A a*2^d ≤ ((linear B C a+1)*d+correction A B C E a)*L.length :=
  Zosterops.uniform_bound h (certified pr h ha) (residual_pos hE a C)

theorem local_rational (pr : Local A B C E) (hA : 0<A) (hE : 0<E)
    (h : Double L) (ha : 1≤a)
    (hr : p*(linear B C a+1)<q*(12*direct A a))
    (hd : p*correction A B C E a≤d) :
    p*2^d≤q*d*L.length :=
  Zosterops.stretch h (certified pr h ha) (residual_pos hE a C)
    (Nat.mul_pos hA (show 0<2*a+1 by omega)) hr hd

theorem local_tune (hp : p*B<q*(12*A)) (C : Nat) :
    p*(linear B C ((C+1)*p+1)+1)<q*(12*direct A ((C+1)*p+1)) := by
  have m := Nat.mul_le_mul_left (2*((C+1)*p+1)+1)
    (show p*B+1≤q*(12*A) from hp)
  have e := Nat.zero_le (C*p)
  unfold linear direct
  grind

/-- Coefficient-independent conversion of a local estimate to the
rational asymptotic bound for exact double covers. -/
theorem local_eventual (pr : Local A B C E) (hA : 0<A) (hE : 0<E)
    (hp : p*B<q*(12*A)) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length := by
  refine ⟨p*correction A B C E ((C+1)*p+1),?_⟩
  intro n W hd hw
  exact local_rational pr hA hE hw (a:=(C+1)*p+1) (by omega) (local_tune hp C) hd

def constant (a : Nat) := correction 531 262 438 366 a

theorem certificate : Local 531 262 438 366 := by
  intro n W I P
  exact grid_bound P

theorem finite_bound (h : Double L) (ha : 1≤a) :
    12*direct 531 a*2^d ≤ ((linear 262 438 a+1)*d+constant a)*L.length :=
  local_finite certificate (by decide) h ha

theorem rational (h : Double L) (ha : 1≤a)
    (hr : p*(linear 262 438 a+1)<q*(12*direct 531 a))
    (hd : p*constant a≤d) : p*2^d≤q*d*L.length :=
  local_rational certificate (by decide) (by decide) h ha hr hd

theorem advance (h : Double L) (hd : 608*constant 65536≤d) :
    608*2^d≤25*d*L.length :=
  rational h (a:=65536) (by decide) (by decide) hd

theorem tune_for (hp : p*131<q*3186) :
    p*(linear 262 438 (110*p+1)+1)<q*(12*direct 531 (110*p+1)) := by
  have hn := Nat.mul_le_mul_left (2*(110*p+1)+1)
    (show p*131+1≤q*3186 from hp)
  unfold direct linear
  grind

/-- The new rational bound, with a smaller parameter than in the
generic conversion. -/
theorem eventual (hp : p*131<q*3186) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length := by
  refine ⟨p*constant (110*p+1),?_⟩
  intro n W hd hw
  exact rational hw (a:=110*p+1) (by omega) (tune_for hp) hd
end

end Ternary.Kiskadee
