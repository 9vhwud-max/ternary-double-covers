import Ternary.Family

/-! Coordinate permutations and independent alphabet permutations. -/
namespace Ternary.Label

def entry {α : Type} (a : Word α 4) (i : Fin 4) : α :=
  if i = 0 then a.1 else if i = 1 then a.2.1 else if i = 2 then a.2.2.1 else a.2.2.2.1

def letter (u : S3) : Side → Side
  | .one i => .one (act u i)
  | .omitOne i => .omitOne (act u i)

structure Move where
  p : Fin 4 → Fin 4
  q : Fin 4 → Fin 4
  left : ∀ i, q (p i) = i
  right : ∀ i, p (q i) = i
  u : Fin 4 → S3

def Move.box (m : Move) (b : Box 4) : Box 4 :=
  (letter (m.u 0) (entry b (m.p 0)), letter (m.u 1) (entry b (m.p 1)),
   letter (m.u 2) (entry b (m.p 2)), letter (m.u 3) (entry b (m.p 3)), ())

def Iso (A B : List (Box 4)) : Prop :=
  ∃ m : Move, (A.map m.box).Perm B

theorem Move.inj (m : Move) {i j} (h : m.p i = m.p j) : i = j :=
  by simpa only [m.left] using congrArg m.q h

end Ternary.Label
