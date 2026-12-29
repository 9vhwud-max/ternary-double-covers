import Ternary.HawkeagleFloor

/-! Count each occurrence on its unique base panel. -/
namespace Ternary.Canopybird
open Lower Chart
set_option maxHeartbeats 5100000
set_option maxRecDepth 5106

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch
variable {q : Panel d}

open Crimsonchat
open Hawkeagle

/-- Boolean membership of a complete test word in a panel. -/
def inside : {d : Nat} → Panel d → Word Bool d → Nat
  | _, .endp, _ => 1
  | _, .keep q, m => inside q m.2
  | _, .fix t q, m => if m.1 = t then inside q m.2 else 0

theorem binary (q : Panel d) (m : Word Bool d) :
    inside q m = 0 ∨ inside q m = 1 := by
  induction q with
  | endp => exact Or.inr rfl
  | keep q ih => exact ih _
  | fix t q ih =>
    rw [inside]
    split
    · exact ih _
    exact Or.inl rfl

theorem area (q : Panel d) : maskSum d (inside q) = 2^left q := by
  induction q with
  | endp => rfl
  | keep q ih =>
    simp only [maskSum,inside,left,ih,Nat.pow_succ,Nat.mul_two]
  | fix t q ih =>
    cases t <;> simp [maskSum,inside,left,ih]

def anchor (q : Panel d) (r : Point d) (a : Item d) :=
  inside q (base r a.1)

def rent (L : List (Item d)) (q : Panel d) (r : Point d) :=
  total L (anchor q r)

theorem scalar_base (r : Point d) (b : Box d)
    (he : inside q (base r b) = 1) : 0 < scalar q r b := by
  induction q with
  | endp => exact Int.zero_lt_one
  | keep q ih => exact ih r.2 b.2 he
  | fix t q ih =>
    change (if decide (b.1.hit r.1 = 0) = t then inside q (base r.2 b.2) else 0) = 1 at he
    split at he
    · next e =>
        have hn (s : Side) (v : Fin 3) : 0 < cell v s (decide (s.hit v = 0)) := by
          cases s <;> rename_i u <;> revert u v <;> decide
        exact Int.mul_pos (e ▸ hn b.1 r.1) (ih r.2 b.2 he)
    contradiction

theorem anchored (h : anchor q r a = 1) : 0 < amount q r a := by
  have hp : 0 < price a := by unfold price; split <;> decide
  exact Int.mul_pos hp (scalar_base r a.1 h)

end Ternary.Canopybird
