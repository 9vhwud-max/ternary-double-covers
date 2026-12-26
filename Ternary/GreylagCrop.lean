import Ternary.FulmarUniform

/-! Four cuts on the leading coordinate of an even list. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

variable {B : List (Box (j+1))}

/-- An occurrence survives exactly two of the four cuts. -/
def shows (u : Cut) (s : Side) := overlap u s % 2

def crop (u : Cut) : List (Box (j+1)) → List (Box j)
  | [] => []
  | b::B => if shows u b.1=1 then b.2::crop u B else crop u B

def carry (B : List (Box (j+1))) (w : Window j) :=
  total B (fun b => isPair b.1 * vol w b.2)

def Even (L : List (Box j)) := ∀ w, total L (vol w) % 2=0

def flat (B : List (Box (j+1))) :=
  ∀ b∈B, ∀ a∈B, b.1=a.1

theorem leading (u : Cut) (s : Side) :
    overlap u s = shows u s + 2*(if u=none then isPair s else 0) := by
  cases s <;> rename_i x <;> cases u with
  | none => revert x; decide
  | some y => revert x y; decide

theorem crop_total (u : Cut) (B : List (Box (j+1))) (w : Window j) :
    total B (vol (d:=j+1) (u,w)) = total (crop u B) (vol w) +
      2*(if u=none then carry B w else 0) := by
  induction B with
  | nil => cases u <;> rfl
  | cons b B ih =>
    rw [total_cons,show vol (d:=j+1) (u,w) b = overlap u b.1 * vol w b.2 from rfl,
        leading,ih,crop]
    have hx : shows u b.1=0 ∨ shows u b.1=1 := by unfold shows;omega
    unfold carry
    rw [total_cons]
    rcases hx with e|e <;> simp only [e,reduceCtorEq,ite_true,ite_false,total_cons] <;>
      split <;> grind

theorem even_crop (h : Even B) (u : Cut) : Even (crop u B) := by
  intro w
  have ht := h (u,w)
  rw [crop_total] at ht
  omega

theorem mark_crop (u : Cut) (B : List (Box (j+1))) (w : Window j) :
    total B (mark (d:=j+1) (u,w)) = total (crop u B) (mark w) := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [total_cons,ih,crop]
    have e : mark (d:=j+1) (u,w) b = shows u b.1 * mark w b.2 := by
      change overlap u b.1 * vol w b.2 % 2 = (overlap u b.1%2)*(vol w b.2%2)
      rw [Nat.mul_mod]
      have ht : overlap u b.1%2 ≤ 1 := by omega
      have hs : vol w b.2%2 ≤ 1 := by omega
      exact Nat.mod_eq_of_lt (by have := Nat.mul_le_mul ht hs; omega)
    rw [e]
    by_cases he : shows u b.1=1
    · simp [he]
    have hz : shows u b.1=0 := by unfold shows at he ⊢;omega
    simp [hz]

end Ternary.Greylag
