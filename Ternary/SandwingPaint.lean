import Ternary.RosetailShapes

/-! The unique canonical box for a given label and point. -/
namespace Ternary.Sandwing
open Cycle Lift
set_option maxHeartbeats 6620000
set_option maxRecDepth 6626

open Rustywing Amberwing Greenbrow Nightbird Emutail Rosetail
variable {d : Nat} {L : List Tile} {b : Tile} {x : Pt}

def paintSide (a i : Hue) := if i=a then Side.one a else Side.omitOne a

def paint (a : Hue) (x : Pt) := x.map (paintSide a)

def stem (d : Nat) (a : Hue) (r : Nat) : Tile :=
  List.replicate r (.one a) ++ List.replicate (d-r) (.omitOne a)

def freq (d : Nat) (L : List Tile) (a : Hue) (r : Nat) :=
  L.count (stem d a r)

theorem paint_tag (a i : Hue) : tag (paintSide a i) = a := by
  unfold paintSide
  split <;> rfl

theorem unique_side {s : Side} {a i : Hue} (k : tag s = a) (h : s.hit i = 1) :
    s = paintSide a i := by
  subst a
  cases s with
  | one j | omitOne j => revert i j; decide

theorem paint_inc (a : Hue) (x : Pt) : inc (paint a x) x = 1 := by
  induction x with
  | nil => rfl
  | cons i x ih =>
    change inc (paintSide a i :: paint a x) (i::x) = 1
    have z : (paintSide a i).hit i = 1 := by clear ih; revert a i; decide
    rw [inc,z,ih]

theorem hit_vals (s : Side) (i : Hue) : s.hit i = 0 ∨ s.hit i = 1 := by
  cases s with
  | one j | omitOne j => revert i j; decide

theorem split_inc {s : Side} {i : Hue} (h : inc (s::b) (i::x) = 1) :
    s.hit i=1 ∧ inc b x=1 := by
  rw [inc] at h
  rcases hit_vals s i with p|p <;> simp [p] at h ⊢
  exact h

theorem unique (v : Canonical b) (h : inc b x = 1) : ∃ a, b=paint a x := by
  obtain ⟨a,j⟩ := v
  refine ⟨a,?_⟩
  induction b generalizing x with
  | nil => cases x <;> first | rfl | cases h
  | cons s b ih =>
    cases x with
    | nil => cases h
    | cons i x =>
      obtain ⟨p,q⟩ := split_inc h
      have w := ih q (fun t k => j t (List.mem_cons_of_mem _ k))
      change s::b = paintSide a i :: paint a x
      rw [unique_side (j s (by simp)) p,w]

theorem paint_ne (n : 1 ≤ x.length) {a i : Hue} (f : a≠i) :
    paint a x ≠ paint i x := by
  cases x with
  | nil => simp at n
  | cons u x =>
    intro h
    have k := congrArg tag (List.cons.inj h).1
    simp only [paint_tag] at k
    exact f k

end Ternary.Sandwing
