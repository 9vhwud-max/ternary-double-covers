import Ternary.ThornbillLines

/-! Axes, pair flags and the two possible centres. -/
namespace Ternary.Motacilla
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird Bellbird Palmchat Groundjay Kinglet Mesite Thornbill
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}


variable {d e f g k₀ v₀ w₀ : I}

variable {δ₀ : Bool}
/-- The order is the cut axis, its two J axes and the rear triple. -/
inductive Pos where
  | S | T | J | A | B | C
deriving DecidableEq

structure Row6 where
  S : Nat
  T : Nat
  J : Nat
  A : Nat
  B : Nat
  C : Nat

def Row6.flag (w : Row6) : Pos → Nat
  | .S => w.S
  | .T => w.T
  | .J => w.J
  | .A => w.A
  | .B => w.B
  | .C => w.C

def Row6.size (w : Row6) := w.S+w.T+w.J+w.A+w.B+w.C

def valid6 (shift : Bool) (w : Row6) :=
  w.S=0 ∨ ban w.A w.B w.C w.T w.J=0 ∨
    (if shift then ban w.B w.C w.A w.T w.J else ban w.A w.B w.C w.T w.J)=0

/-- Both actual minimum planes are part of the data; the second has
either the same centre or a different one, placed first in the rear. -/
structure Field (shift : Bool) where
  L : List (Box 6)
  s : I
  t : I
  j : I
  a : I
  b : I
  c : I
  u : Letter
  v : Letter
  cov : Double L
  size : L.length=78
  dbl : 2≤many L s
  uv : u≠v
  fst : Frame L s u a b c t j
  snd : Frame L s v (if shift then b else a) (if shift then c else b)
    (if shift then a else c) t j

end Ternary.Motacilla
