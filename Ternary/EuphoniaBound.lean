import Ternary.EuphoniaField

/-! A universal coefficient strictly greater than twenty-five. -/
namespace Ternary.Euphonia
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Skua Hoatzin

variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open Kiskadee (direct linear)

def constant (b : Nat) := Anhinga.correction 311450 149477 776820 1545378 b

theorem finite_bound (h : Double L) {b : Nat} (hb : 1≤b) :
    12*direct 311450 b*2^d ≤
      ((linear 149477 776820 b+1)*d+constant b)*L.length :=
  Anhinga.local_finite certificate (by decide) h hb

theorem spend_margin {a b m u k p q z : Nat} (e : 0<a) (h : a*z≤(b*u+k)*m)
    (t : p*(b*u+k)≤q*u*a) : p*z≤q*u*m := by
  have h1 := Nat.mul_le_mul_left p h
  have h2 := Nat.mul_le_mul_right m t
  apply Nat.le_of_mul_le_mul_left _ e
  grind

theorem threshold (h : Double L) {b p q : Nat} (hb : 1≤b)
    (t : p*constant b+p*776821*d+p*149477*(2*b+1)*d ≤ q*3737400*(2*b+1)*d) :
    p*2^d≤q*d*L.length := by
  have e : 0<12*direct 311450 b :=
    Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (by omega))
  apply spend_margin e (finite_bound h hb)
  unfold linear direct
  grind

theorem floor_25 (h : Double L) (hd : constant 20443≤32*d) : 25*2^d≤d*L.length := by
  have t := threshold h (p:=25) (q:=1) (b:=20443) (by decide) (by omega)
  simpa only [Nat.one_mul] using t

/-- The rational quantifier form of a strict improvement over 25. -/
theorem eventual {p q : Nat} (hp : p*149477<q*3737400) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length :=
  Anhinga.local_eventual certificate (by decide) (by decide) hp

theorem beyond :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      25003*2^n ≤ 1000*n*W.length :=
  eventual (by decide)

end Ternary.Euphonia
