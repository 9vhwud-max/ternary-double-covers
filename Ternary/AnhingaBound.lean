import Ternary.AnhingaRate

namespace Ternary.Anhinga
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Heron Pine Auk
open Eider Flamingo Gallinule Hornbill Skua Dotterel Hoatzin
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}

/-! The finite estimate and a rational asymptotic consequence. -/

section
open Kiskadee (direct linear)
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

/-- Coefficient-independent conversion of a local estimate to the
rational asymptotic bound for exact double covers. -/
theorem local_eventual (pr : Local A B C E) (hA : 0<A) (hE : 0<E)
    (hp : p*B<q*(12*A)) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length := by
  refine ⟨p*correction A B C E ((C+1)*p+1),?_⟩
  intro n W hd hw
  exact local_rational pr hA hE hw (a:=(C+1)*p+1) (by omega) (Kiskadee.local_tune hp C) hd
end

/-! The unrestricted double-cover bound. -/

section
open Kiskadee (direct linear)
variable {a p q : Nat}

def constant (a : Nat) := correction 31714 15573 72073 30720 a

theorem certificate : Local 31714 15573 72073 30720 := by
  intro n W I P
  exact grid_price P

theorem finite_bound (h : Double L) (ha : 1≤a) :
    12*direct 31714 a*2^d ≤ ((linear 15573 72073 a+1)*d+constant a)*L.length :=
  local_finite certificate (by decide) h ha

theorem rational (h : Double L) (ha : 1≤a)
    (hr : p*(linear 15573 72073 a+1)<q*(12*direct 31714 a))
    (hd : p*constant a≤d) : p*2^d≤q*d*L.length :=
  local_rational certificate (by decide) (by decide) h ha hr hd

theorem advance (h : Double L) (hd : 391*constant 327680≤d) :
    391*2^d≤16*d*L.length :=
  rational h (a:=327680) (by decide) (by decide) hd

theorem tune_for (hp : p*5191<q*126856) :
    p*(linear 15573 72073 (12013*p+1)+1)<q*(12*direct 31714 (12013*p+1)) := by
  have hn := Nat.mul_le_mul_left (3*(2*(12013*p+1)+1))
    (show p*5191+1≤q*126856 from hp)
  unfold direct linear
  grind

/-- The new rational bound, with a smaller parameter than in the
generic conversion. -/
theorem eventual (hp : p*5191<q*126856) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length := by
  refine ⟨p*constant (12013*p+1),?_⟩
  intro n W hd hw
  exact rational hw (a:=12013*p+1) (by omega) (tune_for hp) hd
end

end Ternary.Anhinga
