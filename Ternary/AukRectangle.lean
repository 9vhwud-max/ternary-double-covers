import Ternary.AukPlane

/-! A partial row and a partial column fix the remaining rectangle. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


variable {p : Map2} {x y a b : Ink}

theorem Plane.vacant (h : Plane p) (e : area p=8) :
    ∃ b : Ink, ∃ a, p a b = 0 := by
  apply Classical.byContradiction
  intro he
  have hp (a b : Ink) : p a b=1 := by
    have := h.bit a b
    have : p a b≠0 := fun g => he ⟨b,a,g⟩
    omega
  simp [area,horiz,sum3,hp] at e

theorem Plane.another (h : Plane p) (e : area p=8) (hp : p a b=0)
    (t : Ink) (ht : t ≠ b) : vert p t=3 := by
  have eb : vert p b ≤ 2 := by
    have : vert p b ≤ p a b + 2*1 := upper3 _ (fun i => h.bit i b) a
    omega
  obtain ⟨z,hz,hz'⟩ := last_ink ht
  rw [area_v,shuffled _ (Ne.symm ht) hz (Ne.symm hz')] at e
  have := h.smallV t; have := h.smallV z; omega

theorem Plane.blankH (h : Plane p) (e : horiz p a=0) (j : Ink) : p a j=0 := by
  have := h.hor a j; omega

theorem Plane.blankV (h : Plane p) (e : vert p b=0) (i : Ink) : p i b=0 := by
  have := h.ver i b; omega

/-- Once both lines through an occupied point omit an entry,
only the remaining two-by-two rectangle can be occupied. -/
theorem Plane.rectangle (h : Plane p) (hp : p x y=1)
    (ha : p a y=0) (hb : p x b=0) :
    (∀ j, p a j=0) ∧ (∀ i, p i b=0) ∧ miss p a b=2 := by
  have hx : horiz p x=2 := by
    have := h.hor x y; have := upper3 _ (h.bit x) b
    unfold horiz at *
    omega
  have hy : vert p y=2 := by
    have := h.ver x y; have : vert p y ≤ p a y + 2*1 := upper3 _ (fun t => h.bit t y) a
    omega
  have hu : mass2 p ≤ 3 := by
    have e := h.cap; have t := h.even
    by_cases hh : mass2 p=4
    · have := h.near (by omega) x y
      have := h.valid x y
      omega
    omega
  have e1 := h.valid a y; have e2 := h.valid x b
  have av := h.thinH (x:=a) (by omega)
  have bv := h.thinV (y:=b) (by omega)
  have ax := h.blankH av; have bx := h.blankV bv
  refine ⟨ax,bx,?_⟩
  have e3 := h.valid a b
  have e4 := h.valid x y
  have ee : area p ≤ horiz p a+2*2 := by
    apply upper3
    intro i
    have := upper3 _ (h.bit i) b
    have := bx i
    unfold horiz; omega
  have := ax b; have := h.even
  omega

def pageX (F : Map3) (a : Ink) : Map2 := F a
def pageY (F : Map3) (b : Ink) : Map2 := fun x z => F x b z
def pageZ (F : Map3) (c : Ink) : Map2 := fun x y => F x y c

/-- Each double omission appearing at one letter of the last axis
also appears at one of its other two letters. -/
structure Book (F : Map3) : Prop where
  side : ∀ x, Plane (pageX F x)
  middle : ∀ y, Plane (pageY F y)
  top : ∀ z, Plane (pageZ F z)
  link : ∀ a b c, 2*miss (pageZ F c) a b ≤ sum3 (fun z => miss (pageZ F z) a b)

theorem area_exchange (F : Map3) :
    sum3 (fun x => area (pageX F x)) = sum3 (fun z => area (pageZ F z)) := by
  simp only [area,horiz,pageX,pageZ,sum3]; omega

end Ternary.Auk
