import Ternary.TagLinksSeparation

/-! Entering an opposite cell along a row with a known omitted tag. -/
namespace Ternary.TagWords
open Cycle Lift
set_option maxHeartbeats 7730000
set_option maxRecDepth 7736

open Rustywing (Hue)
open Snowjay (word)
open Swiftjay (cell)
open Wrenjay (Sees Separates)
open Clayjay (Thin Block)
open Stonjay (projection)
open Birchjay (Sparse)
open Darkjay (Lock)
variable {d : Nat}

def Appears (L : List (Box d)) (i j : Fin d) (x y : Hue) (l : Fin d) (t : Hue) :=
  ∃ c, cell L i j x y c ∧ word c l=t

/-- No two of the permitted cells force different exterior letters. -/
def Flat (L : List (Box d)) (i j : Fin d) (a b : Hue) (l : Fin d) :=
  ∀ s t, Sees L i j a b l s → Sees L i j a b l t → s=t

/-- A common exterior letter across the entire occupied square. -/
def Common (L : List (Box d)) (i j : Fin d) (a b : Hue) (l : Fin d) (t : Hue) :=
  ∀ x y, x≠a → y≠b → Appears L i j x y l t

def Fixed (L : List (Box d)) (i j : Fin d) (a b : Hue) (l : Fin d) (t : Hue) :=
  ∃ x y, x≠a ∧ y≠b ∧ ∀ c, cell L i j x y c → word c l=t

def Controls (L : List (Box d)) (i j : Fin d) (a b : Hue) (l : Fin d) (t : Hue) :=
  ∀ u, Fixed L i j a b l u → u=t

theorem sees {L : List (Box d)} {i j l : Fin d} {a b t : Hue}
    (h : Fixed L i j a b l t) : Sees L i j a b l t := by
  obtain ⟨x,y,p,q,m⟩ := h
  exact ⟨x,y,⟨fun u => (p u).elim,fun u => (q u).elim⟩,m⟩

theorem same_third : ∀ t g u v : Hue,
    t≠g → u≠t → u≠g → v≠t → v≠g → u=v := by decide

theorem enter {L : List (Box d)} {i j l : Fin d} {a b x y t g : Hue}
    (s : Block (projection L i j) a b) (p : x≠a) (q : y≠b)
    (r : Controls L i j a b l t)
    (e : t≠g) (n : ∀ c, cell L i j x y c → word c l≠g) :
    Appears L i j x y l t := by
  obtain ⟨c,h⟩ := Rushjay.nonempty (s _ _ p q)
  apply Classical.byContradiction
  intro m
  have z (b : Box d) (w : cell L i j x y b) : word b l≠t :=
    fun eq => m ⟨b,w,eq⟩
  apply z c h
  apply r
  refine ⟨x,y,p,q,?_⟩
  intro f v
  exact same_third _ _ _ _ e (z f v) (n f v) (z c h) (n c h)

end Ternary.TagWords
