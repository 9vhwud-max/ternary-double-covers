import Ternary.AsphodelOwnersSplit

/-! A source with a tested outer direction. -/
namespace Ternary.AsphodelPassage
open Cycle Lift
set_option maxHeartbeats 15490000
set_option maxRecDepth 15496

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
structure RowAt (L : List (Box d)) (z : Window d) (i j k l : Fin d)
    (a t x : Ink) : Prop where
  fan : Fan L (child z k t) z i j k a
  centre : axis z k=some x
  first : Clean L [i,k,l] z l
  second : Clean L [j,k,l] z l
  kl : k≠l
  il : i≠l
  jl : j≠l

def deck (z : Window d) (i j k : Fin d) (a t y : Ink) :=
  Moorhen.square (child z k t) i j a y

theorem row_mark (h : Double L) (p : RowAt L z i j k l a t x)
    (hb : b∈units L (deck z i j k a t y)) :
    isPair (axis b i)=1 ∧ isPair (axis b j)=1 ∧ isPair (axis b k)=1 :=
  ⟨(both_sides p.fan hb).1,(both_sides p.fan hb).2,home_pair h p.fan hb⟩

end Ternary.AsphodelPassage
