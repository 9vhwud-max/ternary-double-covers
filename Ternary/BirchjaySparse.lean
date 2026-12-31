import Ternary.ClayjaySquare

/-! When a projection has no full row or column the observed square synchronizes. -/
namespace Ternary.Birchjay
open Cycle Lift
set_option maxHeartbeats 7570000
set_option maxRecDepth 7576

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

/-- No tag at one site sees all three tags at a second site. -/
def Sparse (L : List (Box d)) :=
  ∀ i j, Thin (projection L i j)

theorem matrix {L : List (Box d)} {i j : Fin d} (t : Avoid (projection L i j)) :
    MatrixAt (fun b => b∈L) i j := by
  obtain ⟨p,m,h⟩ := t
  refine Limetail.witness p m ?_
  intro c u v
  exact h _ ⟨c,u,rfl,v⟩

theorem sync {L : List (Box d)} {i j : Fin d} {a b : Hue}
    (t : Thin (projection L i j)) (s : Block (projection L i j) a b) :
    Darkjay.Lock L i j a b := by
  intro c u
  have r : projection L i j (word c i) (word c j) := ⟨c,u,rfl,rfl⟩
  change word c i=a ↔ word c j=b
  constructor
  · intro h
    apply Classical.byContradiction
    intro v
    obtain ⟨x,p⟩ := t.2 (word c j)
    by_cases w : x=a
    · rw [←h] at w
      rw [w] at p
      exact p r
    exact p (s _ _ w v)
  intro h
  apply Classical.byContradiction
  intro v
  obtain ⟨y,p⟩ := t.1 (word c i)
  by_cases w : y=b
  · rw [←h] at w
    rw [w] at p
    exact p r
  exact p (s _ _ v w)

theorem gap {L : List (Box d)} (t : Sparse L) (i j : Fin d) (x y : Hue) :
    Scarletjay.Omits (cell L i j x y) i j := by
  intro l _ _
  obtain ⟨v,n⟩ := (t i l).1 x
  refine ⟨v,?_⟩
  rintro c ⟨u,p⟩ q
  exact n ⟨c,u,congrArg Prod.fst p,q⟩

end Ternary.Birchjay
