import Ternary.QuetzalPort

/-! Both triangle extensions meet, and a Boolean third-carrier test. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

def bitB (x y : Bool) := vote true (!x) (!y)
def bitC (z t : Bool) := vote false z (!t)
def bitD (x z : Bool) := vote true x (!z)
def bitE (y t : Bool) := vote false y t

/-- A common test-point prescription for the two shared-axis triangles. -/
def Gate (T : α → α → Bool) (a b c d e : α) (s : Bool) (p : Tile α) :=
  Port a b c d e s (bitB (T b d) (T b e)) (bitC (T d c) (T c e))
    (bitD (T b d) (T d c)) (bitE (T b e) (T c e)) p

theorem Data.rev (h : Data L T) (x : T i j = true) : T j i = false := by
  rw [h.skew (Ne.symm (h.diff x)),x]; rfl

variable {s : Bool} {p : Tile α}

theorem Gate.both (q : Gate T a b c d e s p) (h : Data L T) (g : Bow T a b c d e) :
    Meets (fan T a b c) p ∧ Meets (fan T a d e) p := by
  have u := fan_marks T a b c
  have v := fan_marks T a d e
  constructor
  · apply Port.hits q (fun _ r => u.out r.1 r.2.1 r.2.2.1) (.inl u.dot)
      (.inl u.turn.dot) (.inl u.turn.turn.dot)
    · right
      rw [h.prescribed g.first (h.corner g.first) u (Ne.symm (h.diff g.last.ab))
        (Ne.symm g.bd) (Ne.symm g.cd), g.last.ab,h.skew g.cd]
      rfl
    · right
      rw [h.prescribed g.first (h.corner g.first) u (h.diff g.last.ca)
        (Ne.symm g.be) (Ne.symm g.ce), h.rev g.last.ca]
      rfl
  · apply Port.hits q (fun _ r => v.out r.1 r.2.2.2.1 r.2.2.2.2) (.inl v.dot)
    · right
      rw [h.prescribed g.last (h.corner g.last) v (Ne.symm (h.diff g.first.ab))
        g.bd g.be, g.first.ab, h.skew (Ne.symm g.bd), h.skew (Ne.symm g.be)]
      rfl
    · right
      rw [h.prescribed g.last (h.corner g.last) v (h.diff g.first.ca)
        g.cd g.ce, h.rev g.first.ca, h.skew (Ne.symm g.ce)]
      rfl
    · exact .inl v.turn.dot
    · exact .inl v.turn.turn.dot

/-- For *each* side of the common axis one of eight patterns works.
    No choice of triangle labels is enumerated. -/
theorem patterns (x y z t s : Bool) :
    let B := bitB x y
    let C := bitC z t
    let D := bitD x z
    let E := bitE y t
    (s = B ∧ s = C ∧ s = D ∧ s = E) ∨
    (B = true ∧ C = false ∧ D = true ∧ E = false) ∨
    (s = false ∧ C = true ∧ D = x ∧ E = y) ∨
    (s = true ∧ B = false ∧ D = !z ∧ E = t) ∨
    (s = false ∧ B = !x ∧ C = z ∧ E = true) ∨
    (s = true ∧ B = !y ∧ C = !t ∧ D = false) ∨
    (y = true ∧ z = true) := by
  dsimp only
  cases x <;> cases y <;> cases z <;> cases t <;> cases s <;> decide

end Ternary.Quetzal
