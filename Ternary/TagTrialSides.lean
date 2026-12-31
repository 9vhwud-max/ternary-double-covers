import Ternary.TagTrialTriangle

/-! The stronger side-sensitive matrix test can fail too. -/
namespace Ternary.TagTrial
open Cycle Lift
set_option maxHeartbeats 7700000
set_option maxRecDepth 7706

open Rustywing (Hue)
open Waterjay (coord MatrixAt)
open Amberwing (tag)
open Snowjay (word)
open Marshjay (Colors)
open Bronzejay (Six Atlas)
open Stonjay (projection)
open Woodjay (Bias tilt tilt_mass)
open Dawnfinch (total)
open Grayjay (point)
open Copperjay (rowMass BalancedPair Criterion)
variable {d : Nat}
open TagComparison (SquarePlus)
open Pinejay (Connected)
open Dawnfinch (dot sign)

/-- Both choices of second side, with the same first tag. -/
def Both (L : List (Box d)) (i j : Fin d) (x y : Hue) :=
  (∃ c∈L, word c i=x ∧ coord c j=.one y) ∧
  (∃ c∈L, word c i=x ∧ coord c j=.omitOne y)

theorem entry {L : List (Box d)} {i j : Fin d} {Q : Hue → Hue → Int}
    (h : ∀ c∈L, dot (Q (word c i)) (coord c j)=sign (coord c j))
    {x y : Hue} (v : Both L i j x y) : Q x y=1 ∧ total (Q x)=0 := by
  obtain ⟨⟨c,u,p,g⟩,⟨b,t,q,k⟩⟩ := v
  have m := h c u
  have n := h b t
  rw [p,g] at m
  rw [q,k] at n
  rcases Woodjay.letters y with rfl|rfl|rfl <;>
    simp [dot,sign,Side.hit,total] at m n ⊢ <;> omega

theorem impossible {L : List (Box d)} {i j : Fin d}
    (h : SquarePlus (Both L i j) 2 2) :
    ¬MatrixAt (fun b => b∈L) i j := by
  rintro ⟨Q,p,t⟩
  have e {x y : Hue} (v : Both L i j x y) := entry (L:=L) (i:=i) (j:=j) (Q:=Q) t v
  have a := e (h 0 0 (by decide))
  have b := e (h 0 1 (by decide))
  have c := e (h 1 0 (by decide))
  have f := e (h 1 1 (by decide))
  have g := e (h 2 2 (by decide))
  have w := p 2
  simp only [total] at a b c f g w
  omega

end Ternary.TagTrial
