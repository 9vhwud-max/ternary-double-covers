import Ternary.ShalejaySeparate

/-! A global bound under a cap on distinct tag words per letter. -/
namespace Ternary.Acornjay
open Cycle Lift
set_option maxHeartbeats 7600000
set_option maxRecDepth 7606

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
open Shalejay (all_squares)

theorem fits {L : List (Box d)} (t : Cap L) : Cedarjay.Fits L :=
  Birchjay.use_square (Rushjay.sparse t) (all_squares t)

theorem bound {L : List (Box d)} (t : Cap L) (p : 1≤k)
    (c : ∀ x, tally L x=k) :
    2^d+(k-1)≤L.length ∨ 5*2^d≤4*L.length :=
  Cedarjay.bound (fits t) p c

theorem strict {L : List (Box d)} (t : Cap L) (h : Double L) :
    2^d<L.length := Cedarjay.strict (fits t) h

def Busy (L : List (Box d)) (i : Fin d) (x : Hue) :=
  ∀ u v : Colors d, ∃ c∈L, word c i=x ∧ word c≠u ∧ word c≠v

theorem crowded {L : List (Box d)} (h : Double L) (n : L.length≤2^d) :
    ∃ i x, Busy L i x := by
  apply Classical.byContradiction
  intro p
  apply Nat.not_lt_of_ge n
  apply strict _ h
  intro i x
  apply Classical.byContradiction
  intro r
  refine p ⟨i,x,?_⟩
  intro u v
  apply Classical.byContradiction
  intro t
  apply r
  refine ⟨u,v,?_⟩
  intro c m g
  by_cases e : word c=u
  · exact Or.inl e
  exact Or.inr (Classical.byContradiction fun z => t ⟨c,m,g,e,z⟩)

end Ternary.Acornjay
