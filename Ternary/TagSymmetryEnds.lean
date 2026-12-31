import Ternary.TagSymmetryEquations

/-! The two interacting columns cannot have two uniquely occupied letters. -/
namespace Ternary.TagSymmetry
open Cycle Lift
set_option maxHeartbeats 7810000
set_option maxRecDepth 7816

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open TagBlock (Link)
open TagExterior (Square value plane)
open TagGap (DoubleCell)

def Solo (W : Atlas d) (t : Six) (i : Fin d) := ∀ u, u≠t → W u i≠W t i

def Exclusive (W : Atlas d) (i : Fin d) :=
  ∀ u v, Solo W u i → Solo W v i → u=v

theorem lone {W : Atlas d} {t : Six} {i j : Fin d} (s : Square W t i j)
    {u : Six} (p : Solo W u i) (q : Solo W t i) : u=t := by
  apply Classical.byContradiction
  intro n
  obtain ⟨a,b,c⟩ := Rosejay.third (W t j) (W u j)
  obtain ⟨v,e,f⟩ := s _ _ (q u n) b
  by_cases m : v=u
  · subst v
    exact c f.symm
  exact p v m e

theorem ends {W : Atlas d} {g : Tables d} {t : Six} {i j : Fin d}
    (h : Exact W g) (r : Link W g t i j) : Exclusive W i ∧ Exclusive W j := by
  have s := TagExterior.occupied h r
  have p : Square W t j i := by
    intro a b x y
    obtain ⟨u,m,n⟩ := s b a y x
    exact ⟨u,n,m⟩
  exact ⟨fun _ _ v w => (lone s v r.left).trans (lone s w r.left).symm,
    fun _ _ v w => (lone p v r.right).trans (lone p w r.right).symm⟩

end Ternary.TagSymmetry
