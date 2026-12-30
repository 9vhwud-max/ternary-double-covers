import Ternary.RustywingTotal

/-! Counting each of the six possible sides. -/
namespace Ternary.Amberwing
open Cycle Lift
set_option maxHeartbeats 6560000
set_option maxRecDepth 6566

open Rustywing
variable {d : Nat} {b : Tile}

theorem hues (i : Hue) : i=0 ∨ i=1 ∨ i=2 := by revert i; decide

def tag : Side → Hue
  | .one i | .omitOne i => i

def ones (b : Tile) (i : Hue) := b.count (.one i)
def pairs (b : Tile) (i : Hue) := b.count (.omitOne i)
def rank (b : Tile) := tri (pairs b)
def Canonical (b : Tile) := ∃ i, ∀ s∈b, tag s = i

theorem census (b : Tile) : tri (ones b) + rank b = b.length := by
  induction b with
  | nil => rfl
  | cons s b ih =>
    unfold rank tri ones pairs at *
    cases s with
    | one i | omitOne i =>
      rcases hues i with rfl|rfl|rfl <;>
        simp <;> omega

theorem face_single (i j : Hue) :
    tri (fun x => edge i x * (Side.one j).hit x) =
      if j=i then 0 else 1 := by revert i j; decide

theorem face_pair (i j : Hue) :
    tri (fun x => edge i x * (Side.omitOne j).hit x) =
      if j=i then 2 else 1 := by revert i j; decide

theorem face (i : Hue) (b : Tile) :
    product (edge i) b = if ones b i = 0 then 2^(pairs b i) else 0 := by
  induction b with
  | nil => rfl
  | cons t b ih =>
    rw [product,ih]
    unfold ones pairs
    cases t with
    | one j =>
      rw [face_single]
      by_cases u : j=i <;> simp [u]
    | omitOne j =>
      rw [face_pair]
      by_cases u : j=i
      · simp [u,Nat.pow_succ,Nat.mul_comm] <;> split <;> simp
      · simp [u]

theorem empty_tag {a : Hue} (h : ∀ s∈b, tag s = a) {j : Hue} (n : j≠a) :
    pairs b j = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro v
  exact n (h (.omitOne j) v)

end Ternary.Amberwing
