import Ternary.PapyrusTransfer

/-! An unconditional asymptotic lower coefficient of 177/7. -/
namespace Ternary.Papyrus
open Lower Chart
set_option maxHeartbeats 6340000
set_option maxRecDepth 6346

open Rosewing
open Kiskadee (direct linear)

variable {d : Nat} {L : List (Box d)}

/-- Rational liminf statement with no structural or multiplicity hypotheses. -/
theorem eventual {p q : Nat} (hp : 7*p<177*q) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length :=
  Anhinga.local_eventual reduced (by decide) (by decide) (by omega)

theorem at_quarter :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      101*2^n ≤ 4*n*W.length :=
  eventual (by decide)

theorem comparison :
    (3737400 : Nat)*7<177*149477 ∧ 25*7+2=177 ∧ 101*7<4*177 := by
  decide

end Ternary.Papyrus
