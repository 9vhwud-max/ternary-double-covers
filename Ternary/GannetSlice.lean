import Ternary.GannetRoot

/-! Factor a single coordinate before changing a test. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}

def apart : {d : Nat} → Test d → Box d → Fin d → Int
  | 0, _, _, i => Fin.elim0 i
  | _+1, t, b, i => Fin.cases (motive := fun _ => Int)
      (score t.2 b.2) (fun j => act t.1 b.1 * apart t.2 b.2 j) i

def stub (r : Point d) (m : Word Bool d) (i : Fin d) (a : Item d) :=
  price a * apart (tests r m) a.1 i

def other (m : Word Bool d) (i : Fin d) := put m i (!axis m i)

theorem apart_put (t : Test d) (b : Box d) (i : Fin d) (p : Fin 3 → Int) :
    score (put t i p) b = apart t b i * act p (axis b i) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change act p b.1 * score t.2 b.2 = score t.2 b.2 * act p b.1
      exact Int.mul_comm _ _
    | succ i =>
      change act t.1 b.1 * score (put t.2 i p) b.2 =
        act t.1 b.1 * apart t.2 b.2 i * act p (axis b.2 i)
      rw [ih,Int.mul_assoc]

theorem tests_put (r : Point d) (m : Word Bool d) (i : Fin d) (z : Bool) :
    tests r (put m i z) = put (tests r m) i (probe (axis r i) z) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      exact congrArg (fun u => (probe r.1 m.1,u)) (ih r.2 m.2 i)

theorem bid_put (r : Point d) (m : Word Bool d) (i : Fin d) (a : Item d) (z : Bool) :
    bid r (put m i z) a = stub r m i a * cell (axis r i) (axis a.1 i) z := by
  rw [bid,raw,tests_put,apart_put,stub,Int.mul_assoc]
  rfl

theorem put_mask (m : Word Bool d) (i : Fin d) : put m i (axis m i) = m := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact congrArg (fun u => (m.1,u)) (ih m.2 i)

theorem bid_here (r : Point d) (m : Word Bool d) (i : Fin d) (a : Item d) :
    bid r m a = stub r m i a * cell (axis r i) (axis a.1 i) (axis m i) := by
  simpa only [put_mask] using bid_put r m i a (axis m i)

theorem bid_there (r : Point d) (m : Word Bool d) (i : Fin d) (a : Item d) :
    bid r (other m i) a = stub r m i a * cell (axis r i) (axis a.1 i) (!axis m i) :=
  bid_put r m i a _

end Ternary.Gannet
