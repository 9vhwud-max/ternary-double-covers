import Ternary.BirchjayObstruction

/-! Two label words per letter imply a thin projection. -/
namespace Ternary.Rushjay
open Cycle Lift
set_option maxHeartbeats 7580000
set_option maxRecDepth 7586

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

/-- Two words per fixed tag. These are labels, not occurrences. -/
def Cap (L : List (Box d)) :=
  ∀ i a, ∃ u v : Colors d, ∀ c∈L, word c i=a → word c=u ∨ word c=v

theorem row {L : List (Box d)} (h : Cap L) (i j : Fin d) (x : Hue) :
    ∃ y, ¬projection L i j x y := by
  obtain ⟨u,v,p⟩ := h i x
  obtain ⟨y,a,b⟩ := Rosejay.third (u j) (v j)
  refine ⟨y,?_⟩
  rintro ⟨c,m,n,r⟩
  change word c j=y at r
  rcases p c m n with w|w
  · exact a (r.symm.trans (congrFun w j))
  exact b (r.symm.trans (congrFun w j))

theorem sparse {L : List (Box d)} (h : Cap L) : Sparse L := by
  intro i j
  refine ⟨row h i j,?_⟩
  intro y
  obtain ⟨x,p⟩ := row h j i y
  exact ⟨x,fun ⟨c,m,n,r⟩ => p ⟨c,m,r,n⟩⟩

theorem pigeon {L : List (Box d)} (h : Cap L) {c e f : Box d}
    (u : c∈L) (v : e∈L) (w : f∈L) (i : Fin d)
    (p : word c i=word e i) (q : word c i=word f i) :
    word c=word e ∨ word c=word f ∨ word e=word f := by
  obtain ⟨x,y,t⟩ := h i (word c i)
  have a := t c u rfl
  have b := t e v p.symm
  have r := t f w q.symm
  grind

end Ternary.Rushjay
