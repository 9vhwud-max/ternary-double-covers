import Ternary.MurrePanel

/-! Transport the light lines to actual empty-star sources with three light children. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def atLine (k : Nat) (i : Fin (d+1)) (x : Point d) :=
  glue (sky k) (extendAt (letter x) i none)

def Good (k : Nat) (L : List (Box (d+1+k))) (i : Fin (d+1)) (x : Point d) :=
  Kittiwake.Source L [] (newAxis k i) (atLine k i x) ∧
  ∀ v, Active.count L (child (atLine k i x) (newAxis k i) v) = 2

theorem child_load (A : List (Box (d+1))) (k : Nat) (L : List (Box (d+1+k)))
    (e : strip (d+1) k L = A) (i : Fin (d+1)) (x : Point d) (v : Fin 3) :
    Active.count L (child (atLine k i x) (newAxis k i) v) = tally A (extendAt x i v) := by
  have a : child (atLine k i x) (newAxis k i) v =
      glue (sky k) (letter (extendAt x i v)) := by
    rw [← replace]
    exact put_new _ _ _ _
  rw [a,marked_strip,e,marked]

theorem source_of_two (L : List (Box d)) (w : Window d) (i : Fin d)
    (s : axis w i = none) (e : Active.count L w = 0)
    (g : ∀ v, Active.count L (child w i v) = 2) :
    Kittiwake.Source L [] i w := by
  refine ⟨s,e,rfl,?_⟩
  unfold child at g
  rw [Active.allAt,Active.sum4,sum3,stay w i s,e,g,g,g]

theorem line_iff (A : List (Box (d+1))) (h : ∀ z ∈ A, Wall.AllPair z)
    (k : Nat) (L : List (Box (d+1+k))) (e : strip (d+1) k L = A)
    (i : Fin (d+1)) (x : Point d) : Good k L i x ↔ tri A i x = 1 := by
  rw [light A h]
  constructor
  · intro a v
    rw [← child_load A k L e]
    exact a.2 v
  · intro a
    have g (v) : Active.count L (child (atLine k i x) (newAxis k i) v) = 2 :=
      (child_load A k L e i x v).trans (a v)
    have z : axis (atLine k i x) (newAxis k i) = none :=
      (read_new _ _ _).trans (parent i _)
    exact ⟨source_of_two L _ _ z (clean_panel A h k L e _ i (parent i _)) g,g⟩

noncomputable def pressure (d k : Nat) (L : List (Box (d+1+k))) :=
  sumI (fun i : Fin (d+1) => total (grid d) (fun x =>
    if Good k L i x then 1 else 0))

def panelMass (d k : Nat) (L : List (Box (d+k))) :=
  total (grid d) (fun y => Active.count L (glue (sky k) (letter y)))

theorem pressure_eq (A : List (Box (d+1))) (h : ∀ z ∈ A, Wall.AllPair z)
    (k : Nat) (L : List (Box (d+1+k))) (e : strip (d+1) k L = A) :
    pressure d k L = Lapwing.lines A := by
  unfold pressure Lapwing.lines
  apply congrArg sumI
  funext i
  apply congrArg (total (grid d))
  funext x
  rw [line_iff A h k L e]
  unfold tri
  split <;> simp

theorem panel_eq (A : List (Box d)) (k : Nat) (L : List (Box (d+k)))
    (e : strip d k L = A) : panelMass d k L = marks A := by
  unfold panelMass marks
  apply congrArg (total (grid d))
  funext y
  rw [marked_strip,e,marked]

end Ternary.Murre
