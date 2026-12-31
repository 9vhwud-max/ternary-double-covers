import Ternary.RushjayUnique

/-! One opposite cell fixes its tag at every coordinate. -/
namespace Ternary.Shalejay
open Cycle Lift
set_option maxHeartbeats 7590000
set_option maxRecDepth 7596

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord MatrixAt)
open Rainjay (alt away alternatives)
open Limetail (distinct banned)
open Swiftjay (spot cell)
open Snowjay (word)
variable {d k : Nat}
open Clayjay (Thin Block Avoid)
open Stonjay (projection)
open Birchjay (Sparse Distinguished)
open Marshjay (Colors)
open Rushjay (Cap)
open Wrenjay (Sees Separates)

theorem reads {L : List (Box d)} (h : Cap L) {i j : Fin d} {a b : Hue}
    (s : Block (projection L i j) a b) {x y : Hue} (p : x≠a) (q : y≠b)
    {c : Box d} (u : cell L i j x y c) (l : Fin d) :
    Sees L i j a b l (word c l) := by
  obtain ⟨z,m,n⟩ := Rosejay.third b y
  refine ⟨x,y,⟨fun w => (p w).elim,fun w => (q w).elim⟩,?_⟩
  intro e v
  exact congrFun (Rushjay.unique h v u (s x z p m) n.symm) l

theorem some_diff {L : List (Box d)} (h : Cap L)
    {c e f : Box d} (u : c∈L) (v : e∈L) (w : f∈L)
    (x : word c≠word e) (y : word c≠word f) (z : word e≠word f)
    (l : Fin d) : word c l≠word e l ∨ word c l≠word f l := by
  by_cases p : word c l=word e l
  · refine Or.inr (fun q => ?_)
    exact (Rushjay.pigeon h u v w l p q).elim x (fun r => r.elim y z)
  exact Or.inl p

end Ternary.Shalejay
