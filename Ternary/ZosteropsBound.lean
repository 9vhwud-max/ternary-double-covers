import Ternary.ZosteropsUniform

/-! Improved unrestricted asymptotics with a rational threshold theorem. -/
namespace Ternary.Zosterops
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


def fee (a : Nat) := correction (demand a) (unitPrice a) (toll a)

theorem finite_bound (h : Double L) {a : Nat} (ha : 1≤a) :
    12*demand a*2^d ≤ ((unitPrice a+1)*d+fee a)*L.length :=
  uniform_bound h (certified h ha) (Nat.mul_pos (by decide) (scale_pos ha))

theorem rational (h : Double L) {a p q : Nat} (ha : 1≤a)
    (hr : p*(unitPrice a+1) < q*(12*demand a)) (hd : p*fee a ≤ d) :
    p*2^d ≤ q*d*L.length :=
  stretch h (certified h ha) (Nat.mul_pos (by decide) (scale_pos ha))
    (by unfold demand; omega) hr hd

/-- A concrete coefficient above the former unrestricted bound. -/
theorem advance (h : Double L) (hd : 1921*fee 65536 ≤ d) :
    1921*2^d ≤ 80*d*L.length :=
  rational h (a:=65536) (by decide) (by decide) hd

theorem tune_for {p q : Nat} (hp : p*18525 < q*(12*37070)) :
    p*(unitPrice (p*18445+1)+1) < q*(12*demand (p*18445+1)) := by
  have hn := Nat.mul_le_mul_left (p*18445+1)
    (show p*18525+1 ≤ q*(12*37070) from hp)
  unfold unitPrice demand
  grind

/-- Every smaller rational coefficient works, with a computable
dimension threshold independent of the input list of boxes. -/
theorem eventual {p q : Nat} (hp : p*18525 < q*(12*37070)) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D ≤ n → Double W →
      p*2^n ≤ q*n*W.length := by
  refine ⟨p*fee (p*18445+1),?_⟩
  intro n W hd hw
  exact rational hw (a:=p*18445+1) (by omega) (tune_for hp) hd

end Ternary.Zosterops
