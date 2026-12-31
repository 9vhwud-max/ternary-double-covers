import Ternary.TagTallyObserved

/-! The common-input table measures the budget. -/
namespace Ternary.TagMass
open Cycle Lift
set_option maxHeartbeats 8020000
set_option maxRecDepth 8026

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
def total (g : Tables d) : Bits d → Nat := fun z => sum6 (fun s => g s z)

theorem mass (g : Tables d) : area (total g)=bill g := area6 g

theorem difference (g : Tables d) (i j : Fin d) (z : Bits d) :
    bend (total g) i j z=int6 (fun s => bend (g s) i j z) := by
  simp only [bend,slope,total,sum6,int6,Int.natCast_add]
  omega

theorem reduce {p : Match} {a : Hue} {i j : Fin d} {W : Atlas d} {u v : Six}
    (n : u≠v) (c : ∀ s, (W s i≠a ∧ W s j≠banned p a) ↔ s=u ∨ s=v)
    (f : Six → Int) :
    int6 (fun s => piece p a (W s i) (W s j) (f s))=f u+f v := by
  let e := fun s => piece p a (W s i) (W s j) (f s)
  have b (t : Six) (k : t≠u) (m : t≠v) : e t=0 :=
    ite_eq_right fun z => ((c t).mp z).elim k m
  have r : e u=f u := ite_eq_left ((c u).mpr (.inl rfl))
  have s : e v=f v := ite_eq_left ((c v).mpr (.inr rfl))
  exact (two n e b).trans (by rw [r,s])

end Ternary.TagMass
