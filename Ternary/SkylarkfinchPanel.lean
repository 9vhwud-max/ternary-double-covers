import Ternary.CranehawkMixed

/-! Interleave ternary positions with fixed signed tests. -/
namespace Ternary.Skylarkfinch
open Lower Chart
set_option maxHeartbeats 5070000
set_option maxRecDepth 5076

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}

/-- A signed contraction pattern, allowing any interleaving of fixed
Boolean bits and untouched ternary positions. -/
inductive Panel : Nat → Type
  | endp : Panel 0
  | keep {d : Nat} : Panel d → Panel (d+1)
  | fix {d : Nat} : Bool → Panel d → Panel (d+1)

def left : {d : Nat} → Panel d → Nat
  | _, .endp => 0
  | _, .keep q => left q + 1
  | _, .fix _ q => left q

def retain : {d : Nat} → (q : Panel d) → Box d → Box (left q)
  | _, .endp, _ => ()
  | _, .keep q, b => (b.1, retain q b.2)
  | _, .fix _ q, b => retain q b.2

def scalar : {d : Nat} → Panel d → Point d → Box d → Int
  | _, .endp, _, _ => 1
  | _, .keep q, r, b => scalar q r.2 b.2
  | _, .fix t q, r, b => cell r.1 b.1 t * scalar q r.2 b.2

def amount (q : Panel d) (r : Point d) (a : Item d) : Int :=
  price a * scalar q r a.1

def wire : {d : Nat} → (q : Panel d) → Point d → Point (left q) → Test d
  | _, .endp, _, _ => ()
  | _, .keep q, r, p => (atLetter p.1,wire q r.2 p.2)
  | _, .fix t q, r, p => (probe r.1 t,wire q r.2 p)

theorem left_bound (q : Panel d) : left q ≤ d := by
  induction q with
  | endp => exact Nat.le_refl _
  | keep q ih => exact Nat.succ_le_succ ih
  | fix t q ih => exact Nat.le_succ_of_le ih

theorem normalized (q : Panel d) (r : Point d) (p : Point (left q)) :
    norm (wire q r p) := by
  induction q with
  | endp => trivial
  | keep q ih =>
    exact ⟨(by decide : ∀ x : Fin 3, atLetter x 0 + atLetter x 1 + atLetter x 2 = 1) p.1,
      ih r.2 p.2⟩
  | fix t q ih =>
    exact ⟨(by decide : ∀ x : Fin 3, ∀ u : Bool, probe x u 0 + probe x u 1 + probe x u 2 = 1)
      r.1 t,ih r.2 p⟩

end Ternary.Skylarkfinch
