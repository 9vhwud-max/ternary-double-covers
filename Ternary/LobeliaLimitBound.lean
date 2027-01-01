import Ternary.LobeliaLimitTransfer

/-! Universal asymptotic coefficient of fifty-one halves. -/
namespace Ternary.LobeliaLimit
open Cycle Lift
set_option maxHeartbeats 17140000
set_option maxRecDepth 17146

open Lower Chart LobeliaComplete
open Kiskadee (direct linear)
variable {d : Nat} {L : List (Box d)}
/-- In rational form: liminf of d f(d) / 2^d is at least 51/2. -/
theorem eventual {p q : Nat} (hp : 2*p<51*q) :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      p*2^n ≤ q*n*W.length :=
  Anhinga.local_eventual reduced (by decide) (by decide) (by omega)

theorem now_above :
    ∃ D : Nat, ∀ {n : Nat} {W : List (Box n)}, D≤n → Double W →
      509*2^n ≤ 20*n*W.length :=
  eventual (by decide)

theorem comparison :
    (177 : Nat)*20<509*7 ∧ 509*2<20*51 ∧ 7*51-2*177=3 := by
  decide

end Ternary.LobeliaLimit
