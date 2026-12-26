import Ternary.OwletPoint

/-! The colour contrast as a difference of two physical evaluations. -/
namespace Ternary.Owlet
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint Gannet Nightjar
open scoped Classical
variable {d : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

/-- A nonroot colour contrast. It is zero on exactly the two
sides on which the two nonroot letters agree. -/
def tilt (u : Fin 3) (s : Side) : Int :=
  (s.hit (u+1) : Int) - (s.hit (u+2) : Int)

def hue (r : Point d) (i : Fin d) (a : Item d) :=
  tilt (axis r i) (axis a.1 i)

def Bridge (r : Point d) (a : Item d) (i : Fin d) :=
  axis a.1 i = .omitOne (axis r i)

theorem hue_set (r : Point d) (i : Fin d) (a : Item d) :
    hue r i a = -1 ∨ hue r i a = 0 ∨ hue r i a = 1 := by
  have e (u : Fin 3) (s : Side) : tilt u s = -1 ∨ tilt u s = 0 ∨ tilt u s = 1 := by
    cases s <;> rename_i v <;> revert u v <;> decide
  exact e _ _

theorem bridge_iff (e : Root.agreement r a.1 = 0) :
    hue r i a = 0 ↔ Bridge r a i := by
  have c (u : Fin 3) (s : Side) : s ≠ .one u → (tilt u s = 0 ↔ s = .omitOne u) := by
    cases s <;> rename_i v <;> revert u v <;> decide
  exact c _ _ (clean_iff.mp e i)

theorem hue_dot (r : Point d) (i : Fin d) : hue r i (tip r) = 0 := by
  unfold hue tip
  simp only [dot_axis]
  exact (by decide : ∀ u, tilt u (.one u) = 0) _

theorem tilt_row (x : Fin 3) (s : Side) (z : Bool) :
    tilt x s * (cell x s z + cell x s (!z)) =
    act (atLetter (x+1)) s - act (atLetter (x+2)) s := by
  cases s <;> rename_i y <;> revert x y z <;> decide

def arraySum (L : List (Item d)) (g : Item d → Int) (t : Test d) :=
  zsum L (fun a => g a * (price a * score t a.1))

def col (r : Point d) (t : Test d) (i : Fin d) (z : Bool) :=
  put t i (probe (axis r i) z)

def seen (r : Point d) (t : Test d) (i : Fin d) (x : Fin 3) :=
  put t i (atLetter (axis r i+x))

theorem shift_hue (L : List (Item d)) (g : Item d → Int) (t : Test d)
    (r : Point d) (i : Fin d) (z : Bool) :
    arraySum L (fun a => hue r i a * g a) (col r t i z) +
    arraySum L (fun a => hue r i a * g a) (col r t i (!z)) =
    arraySum L g (seen r t i 1) - arraySum L g (seen r t i 2) := by
  unfold arraySum
  rw [← zsum_plus,← z_diff]
  apply z_eq
  intro a _
  unfold col seen hue
  simp only [apart_put]
  have e := tilt_row (axis r i) (axis a.1 i) z
  unfold cell at e
  grind

theorem unweighted (h : Covers L) {t : Test d} (e : norm t) :
    arraySum L (fun _ => 1) t = 2 := by
  simpa only [arraySum,Int.one_mul] using probe_sum e h

theorem first (h : Covers L) (r : Point d) (i : Fin d) {t : Test d} (e : norm t)
    (z : Bool) :
    arraySum L (hue r i) (col r t i z) + arraySum L (hue r i) (col r t i (!z)) = 0 := by
  have a := shift_hue L (fun _ => 1) t r i z
  simp only [Int.mul_one,seen,unweighted h (replace_norm e _ _)] at a
  exact a.trans (by decide)

end Ternary.Owlet
