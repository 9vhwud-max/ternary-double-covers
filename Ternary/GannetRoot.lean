import Ternary.GannetTag

/-! Signed probes on the Boolean mask cube. -/
namespace Ternary.Gannet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint
variable {d : Nat} {r : Point d} {m : Word Bool d} {b c : Box d}

variable {a : Item d} {L : List (Item d)} {i : Fin d}

def atLetter (x y : Fin 3) : Int := if y=x then 1 else 0
def probe (r : Fin 3) (t : Bool) (x : Fin 3) : Int :=
  if t then (if x=r then -1 else 1) else atLetter r x

def cell (r : Fin 3) (s : Side) (t : Bool) := act (probe r t) s

def tests : {d : Nat} → Point d → Word Bool d → Test d
  | 0, _, _ => ()
  | _+1, r, m => (probe r.1 m.1,tests r.2 m.2)

def raw (r : Point d) (b : Box d) (m : Word Bool d) := score (tests r m) b

def bid (r : Point d) (m : Word Bool d) (a : Item d) := price a * raw r a.1 m

theorem raw_cons {d : Nat} (r : Point (d+1)) (b : Box (d+1)) (m : Word Bool (d+1)) :
    raw r b m = cell r.1 b.1 m.1 * raw r.2 b.2 m.2 := rfl

theorem tests_norm (r : Point d) (m : Word Bool d) : norm (tests r m) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    exact ⟨(by decide : ∀ x : Fin 3, ∀ t : Bool, probe x t 0 + probe x t 1 + probe x t 2 = 1)
      r.1 m.1,ih r.2 m.2⟩

theorem bid_total (h : Covers L) (r : Point d) (m : Word Bool d) :
    zsum L (bid r m) = 2 :=
  probe_sum (tests_norm r m) h

theorem structure_cell (x : Fin 3) (s : Side) :
    if s = .one x then cell x s false = 1 ∧ cell x s true = -1
    else (cell x s false = 1 ∧ cell x s true = 0) ∨
         (cell x s false = 0 ∧ cell x s true = 1) ∨
         (cell x s false = 0 ∧ cell x s true = 2) := by
  cases s <;> rename_i t <;> revert t x <;> decide

theorem signs (x : Fin 3) (s : Side) (h : s ≠ .one x) (t : Bool) :
    0 ≤ cell x s t ∧ 1 ≤ cell x s t + cell x s (!t) := by
  have ht := structure_cell x s
  rw [ite_eq_right h] at ht
  cases t <;> simp only [Bool.not_true,Bool.not_false] <;> omega

theorem omitted (x : Fin 3) :
    cell x (.omitOne x) false = 0 ∧ cell x (.omitOne x) true = 2 := by
  revert x; decide

theorem simple_sides (x : Fin 3) (s : Side) (t : Bool) :
    cell x s t ≤ 2 ∧ (1 < cell x s t → t=true ∧ s = .omitOne x) := by
  cases s <;> rename_i y <;> revert t y x <;> decide

theorem price_ge (a : Item d) : 0 < price a := by
  unfold price; split <;> decide

end Ternary.Gannet
