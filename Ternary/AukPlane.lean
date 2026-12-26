import Ternary.AukThree

/-! The incidence and omission inequalities of a light all-pair plane. -/
namespace Ternary.Auk
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine


def horiz (p : Map2) (x : Ink) := sum3 (p x)
def vert (p : Map2) (y : Ink) := sum3 (fun x => p x y)
def area (p : Map2) := sum3 (horiz p)
def mass2 (p : Map2) := area p / 2
def miss (p : Map2) (x y : Ink) :=
  mass2 p + 2*p x y - (horiz p x + vert p y)

structure Plane (p : Map2) : Prop where
  bit : ∀ x y, p x y ≤ 1
  hor : ∀ x y, 2*p x y ≤ horiz p x
  ver : ∀ x y, 2*p x y ≤ vert p y
  even : area p = 2*mass2 p
  valid : ∀ x y, miss p x y + horiz p x + vert p y = mass2 p + 2*p x y

variable {p : Map2} {x y : Ink}

theorem area_v (p : Map2) : area p = sum3 (vert p) := switch3 p

theorem Plane.smallH (h : Plane p) (x : Ink) : horiz p x ≤ 3 :=
  bounded3 _ (h.bit x)

theorem Plane.smallV (h : Plane p) (y : Ink) : vert p y ≤ 3 :=
  bounded3 _ (fun x => h.bit x y)

theorem Plane.cap (h : Plane p) : area p ≤ 8 := by
  have e : area p ≤ 3*3 := bounded3 _ h.smallH
  have := h.even; omega

theorem Plane.largeH (h : Plane p) (e : horiz p x = 3) (y : Ink) : p x y=1 := by
  have := upper3 _ (h.bit x) y
  have := h.bit x y
  unfold horiz at e
  omega

theorem Plane.largeV (h : Plane p) (e : vert p y = 3) (x : Ink) : p x y=1 := by
  have : vert p y ≤ p x y + 2*1 := upper3 _ (fun t => h.bit t y) x
  have := h.bit x y
  omega

theorem Plane.thinH (h : Plane p) (e : horiz p x ≤ 1) : horiz p x = 0 := by
  have hh (j : Ink) : p x j=0 := by have := h.hor x j; omega
  simp [horiz,sum3,hh]

theorem Plane.thinV (h : Plane p) (e : vert p y ≤ 1) : vert p y = 0 := by
  have hh (i : Ink) : p i y=0 := by have := h.ver i y; omega
  simp [vert,sum3,hh]

theorem Plane.full_corner (h : Plane p) (e : horiz p x=3) (f : vert p y=3) :
    area p = 8 := by
  have ha (a : Ink) : 2 ≤ horiz p a := by
    have := h.hor a y
    rw [h.largeV f] at this
    exact this
  obtain ⟨a,b,p1,p2,p3⟩ := other_two x
  have e1 := ha a; have e2 := ha b
  have hi : area p = horiz p x + horiz p a + horiz p b := shuffled _ p1 p2 p3
  have := h.cap; have := h.even; omega

theorem Plane.near (h : Plane p) (e : area p=8) (a b : Ink) :
    2 ≤ horiz p a ∧ 2 ≤ vert p b ∧ miss p a b ≤ 1 ∧
      (p a b=0 → miss p a b=0) ∧ (miss p a b=1 → horiz p a=3 ∨ vert p b=3) := by
  have ea : area p ≤ horiz p a+2*3 := upper3 _ h.smallH _
  have eb := upper3 _ h.smallV b
  rw [←area_v] at eb
  have ev := h.valid a b; have em := h.even
  have hb := h.bit a b; have ed := h.smallH a; have ec := h.smallV b
  have eg : 5 ≤ horiz p a + vert p b ∨ p a b=0 := by
    by_cases ez : p a b=0
    · exact .inr ez
    obtain ⟨i,j,p1,p2,p3⟩ := other_two a
    have hx : area p=horiz p a+horiz p i+horiz p j := shuffled _ p1 p2 p3
    have hy : vert p b=p a b+p i b+p j b := shuffled (fun t => p t b) p1 p2 p3
    have hi := h.smallH i; have hj := h.smallH j
    by_cases he : horiz p a=2
    · rw [h.largeH (show horiz p i=3 by omega),h.largeH (show horiz p j=3 by omega)] at hy
      omega
    omega
  omega

end Ternary.Auk
