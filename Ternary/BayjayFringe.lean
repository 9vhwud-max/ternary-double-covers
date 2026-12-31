import Ternary.BayjayWall

/-! A short path criterion and an exponential alphabet of allowed words. -/
namespace Ternary.Bayjay
open Cycle Lift
set_option maxHeartbeats 7260000
set_option maxRecDepth 7266

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay
open Dustjay
open Cloudjay
open Mossjay
open Pinejay
open Stonjay

/-- The selected cell is missing, or a rectangle through it is blank elsewhere. -/
def Clear (E : Hue → Hue → Prop) (a b : Hue) :=
  E a b → ∃ u v, ¬E a v ∧ ¬E u v ∧ ¬E u b

theorem from_clear {E : Hue → Hue → Prop} {a b : Hue} (p : Clear E a b) :
    Connected E a b := by
  intro A B h
  by_cases n : E a b
  · obtain ⟨u,v,i,j,l⟩ := p n
    exact (h a v i).trans ((h u v j).symm.trans (h u b l))
  exact h a b n

theorem rectangle_test {L : List (Box d)} {e : Colors d}
    (h : ∀ x, tally L x=k)
    (q : ∀ i j, i≠j → Clear (projection L i j) (e i) (e j)) :
    2*L.length=k*2^d+pool L e (endBit d true) :=
  excess h ((equivalence L e).mp fun i j n => from_clear (q i j n))

/-- Every word is binary, or differs from the all-zero word by a single 2. -/
def Fringe (L : List (Box d)) :=
  ∀ b∈L, ∀ i j, i≠j → tag (coord b i)=2 → tag (coord b j)=0

theorem fringe_route {L : List (Box d)} (p : Fringe L) : Routed L (fun _ => 1) := by
  intro i j n
  apply from_clear
  intro _
  refine ⟨2,2,?_,?_,?_⟩
  · rintro ⟨b,t,u,v⟩
    have a := p b t j i (Ne.symm n) v
    exact (by decide : (1:Hue)≠0) (u.symm.trans a)
  · rintro ⟨b,t,u,v⟩
    have a := p b t i j n u
    exact (by decide : (2:Hue)≠0) (v.symm.trans a)
  rintro ⟨b,t,u,v⟩
  have a := p b t i j n u
  exact (by decide : (1:Hue)≠0) (v.symm.trans a)

theorem fringe {L : List (Box d)} (h : Double L) (p : Fringe L) :
    2^d<L.length := strict h (fringe_route p)

end Ternary.Bayjay
