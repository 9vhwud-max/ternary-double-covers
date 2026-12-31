import Ternary.TagAssignPartition

/-! Conservation for arbitrary four-point comparisons. -/
namespace Ternary.TagTally
open Cycle Lift
set_option maxHeartbeats 8010000
set_option maxRecDepth 8016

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
open TagExterior (value plane)
open Bronzejay (Balanced Twice pair_only)
open Clayjay (Thin Avoid Block)
open Limetail (Match banned distinct)
open TagPairs (occ)
open TagAssign (piece inj)
def delta (W : Atlas d) (g : Tables d) (i j : Fin d) (x : Colors d)
    (a b c e : Hue) (s : Six) := Skyjay.contrast (W s) (g s) x i j a b c e

theorem zero {W : Atlas d} {g : Tables d} (h : Exact W g)
    (i j : Fin d) (x : Colors d) (a b c e : Hue) :
    int6 (delta W g i j x a b c e)=0 := by
  have p (s r : Hue) : int6 (fun w => Skyjay.cell (W w) (g w) x i j s r)=((2:Nat) : Int) := by
    have z := congrArg (fun n : Nat => (n : Int)) (h (put (put x j r) i s))
    simpa only [sum6,int6,Skyjay.cell,Int.natCast_add] using z
  have u := p a b
  have v := p c b
  have w := p a e
  have z := p c e
  simp only [delta,Skyjay.contrast,int6] at *
  omega

theorem off (w : Colors d) (f : Bits d → Nat) (i j : Fin d)
    (x : Colors d) (a b c e : Hue)
    (m : (w i≠a ∧ w i≠c) ∨ (w j≠b ∧ w j≠e)) :
    Skyjay.contrast w f x i j a b c e=0 := by
  rcases m with ⟨u,v⟩|⟨u,v⟩ <;>
    simp only [Skyjay.contrast,Skyjay.cell,see_edit,Ne.symm u,Ne.symm v,decide_false] <;>
    omega

end Ternary.TagTally
