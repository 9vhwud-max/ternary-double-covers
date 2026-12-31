import Ternary.BalanceExteriorPair

/-! A missing permutation cancels the aggregate bend with only local balance. -/
namespace Ternary.BalancePolar
open Cycle Lift
set_option maxHeartbeats 8290000
set_option maxRecDepth 8296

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
open TagMass (total)
open TagFlat (Synchronized)
open TagObstruction (joint)
open BalanceWeight (mix freeze faces Outside)
open BalanceExterior (Local)
open TagMass (reduce difference)
theorem bits {W : Atlas d} {g : Tables d} (h : Exact W g)
    {p : Match} (m : distinct p) {i j : Fin d} (b : Local W i j)
    (z : ∀ s, W s j≠banned p (W s i)) (a : Hue) (y : Bits d) :
    int6 (fun s => piece p a (W s i) (W s j) (bend (g s) i j y))=0 := by
  have miss : ¬occ W i j a (banned p a) := by
    rintro ⟨s,u,v⟩
    exact z s (by rw [u,v])
  obtain ⟨s,t,n,c⟩ := BalanceExterior.pair b miss
  rw [reduce n c (fun s => bend (g s) i j y)]
  apply TagSplit.to_bits (W:=W) (g:=g) (s:=s) (t:=t)
  intro x
  rw [←reduce n c (value W g i j x)]
  exact TagTally.observed h m z _ x

theorem missing {W : Atlas d} {g : Tables d} (h : Exact W g)
    {i j : Fin d} (b : Local W i j) (z : Avoid (occ W i j)) (y : Bits d) :
    bend (total g) i j y=0 := by
  obtain ⟨p,m,e⟩ := z
  have r (s : Six) : W s j≠banned p (W s i) := fun w => e _ ⟨s,rfl,w⟩
  rw [difference]
  exact TagAssign.gather W m r _ (fun a => bits h m b r a y)

end Ternary.BalancePolar
