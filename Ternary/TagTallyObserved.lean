import Ternary.TagTallyContrast

/-! The selected pair cancels at every ternary observation. -/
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
theorem read_piece {p : Match} (m : distinct p) (w : Colors d)
    (f : Bits d → Nat) (i j : Fin d) (x : Colors d) (a : Hue)
    (z : w j≠banned p (w i)) :
    Skyjay.contrast w f x i j (alt a false) (banned p (alt a true))
      (alt a true) (banned p (alt a false)) =
    piece p a (w i) (w j) (bend f i j (observe w x)) := by
  have k := TagAssign.different a
  have v : banned p (alt a false)≠banned p (alt a true) := fun t => k (inj m t.symm)
  unfold piece
  split
  · rename_i u
    rcases TagAssign.cross m u.1 u.2 z with ⟨r,s⟩|⟨r,s⟩
    · exact Skyjay.direct _ _ _ _ _ _ _ _ _ r s k v
    exact Skyjay.reverse _ _ _ _ _ _ _ _ _ r s k v
  rename_i n
  apply off
  by_cases r : w i=a
  · exact .inl ⟨fun e => away _ _ (r.symm.trans e).symm,fun e => away _ _ (r.symm.trans e).symm⟩
  have s : w j=banned p a := Classical.byContradiction fun t => n ⟨r,t⟩
  exact .inr ⟨fun e => away _ _ (inj m (s.symm.trans e).symm),
    fun e => away _ _ (inj m (s.symm.trans e).symm)⟩

theorem observed {W : Atlas d} {g : Tables d} (h : Exact W g)
    {p : Match} (m : distinct p) {i j : Fin d}
    (z : ∀ s, W s j≠banned p (W s i)) (a : Hue) (x : Colors d) :
    int6 (fun s => piece p a (W s i) (W s j) (value W g i j x s))=0 := by
  have u := zero h i j x (alt a false) (banned p (alt a true))
      (alt a true) (banned p (alt a false))
  have b (s : Six) := read_piece m (W s) (g s) i j x a (z s)
  simpa only [int6,delta,b,value] using u

end Ternary.TagTally
