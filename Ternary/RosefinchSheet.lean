import Ternary.RosefinchPanel

/-! Integral recurrences for arbitrary trace functions. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

def sheet (L : List (Box j)) (f : Nat → Nat) (w : Window j) := f (total L (vol w))

theorem one_coeff (r : Box (j+1)) {a} (h : Single B a)
    (f : Nat → Nat) (z : f 0=0) :
    coeff r (sheet B f) = 2*↑(zed r.1) * coeff r.2 (sheet (Row B) f) := by
  rw [coeff]
  rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;>
    cases e : r.1 <;>
    simp [pick,sheet,single_sum h,overlap,Side.hit,zed,z,coeff_zero] <;> unfold sheet <;> omega

theorem one_count {a} (h : Single B a) (f : Nat → Nat) (z : f 0=0) :
    census 1 1 (sheet B f) = 2*census 1 1 (sheet (Row B) f) := by
  rw [census]
  rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;>
    simp [sheet,single_sum h,overlap,Side.hit,z,census_add] <;> unfold sheet <;> omega

def shift (f : Nat → Nat) (n : Nat) := f (2*n)

theorem pair_coeff (q : DoubleSide B) (f : Nat → Nat) :
    coeff r (sheet B f) = pick r.1 (fun u =>
      match u with
      | none => coeff r.2 (sheet (Row B) (shift f))
      | some a => coeff r.2 (sheet (crop (some a) B) f)) := by
  rw [coeff]
  apply congrArg (pick r.1)
  funext u
  cases u <;> simp only [sheet,double_sum q,letter_sum] <;> rfl

theorem pair_count (q : DoubleSide B) (f : Nat → Nat) :
    census 1 1 (sheet B f)=
      census 1 1 (sheet (Row B) (shift f)) +
      (census 1 1 (sheet (crop (some 0) B) f) +
       census 1 1 (sheet (crop (some 1) B) f) +
       census 1 1 (sheet (crop (some 2) B) f)) := by
  rw [census]
  simp only [Nat.one_mul,census_add,sheet,double_sum q,letter_sum]
  rfl

theorem off_row (h : Panel B) {n : Fin j} {v : Fin 3}
    (k : ∀ x∈B, axis x n.succ=.one v) (s : L ⊆ Row B) :
    Panel L ∧ ∀ x∈L, axis x n=.one v := by
  refine ⟨panel_sub h s, fun x hx => ?_⟩
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (s hx)
  exact k t ht

end Ternary.Rosefinch
