import Ternary.BalanceExteriorLocal

/-! A local synchronized pair and its complementary singletons. -/
namespace Ternary.BalanceExterior
open Cycle Lift
set_option maxHeartbeats 8280000
set_option maxRecDepth 8286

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
theorem pair {W : Atlas d} {i j : Fin d} (h : Local W i j) {a b : Hue}
    (n : ¬occ W i j a b) :
    ∃ p q, p≠q ∧ ∀ s, (W s i≠a ∧ W s j≠b) ↔ s=p ∨ s=q := by
  rw [←occupied W i j] at n
  simpa only [first,second] using TagPairs.other_two (balanced h) n

theorem sync {W : Atlas d} {i j : Fin d} (h : Local W i j) {a b : Hue}
    (p : Block (occ W i j) a b) : ∃ u v, Synchronized W i j a b u v := by
  rw [←occupied W i j] at p
  obtain ⟨u,v,t⟩ := TagFlat.sync (balanced h) p
  exact ⟨u,v,t.ne,by simpa only [first] using t.row,by simpa only [second] using t.col⟩

theorem lone {W : Atlas d} {i j : Fin d} (h : Local W i j) {a b : Hue}
    (p : Block (occ W i j) a b)
    {s t : Six} (r : W s i≠a) (c : W s j≠b)
    (e : W t i=W s i) (f : W t j=W s j) : t=s := by
  rw [←occupied W i j] at p
  apply TagFlat.lone (balanced h) p
  · simpa only [first] using r
  · simpa only [second] using c
  · simpa only [first] using e
  simpa only [second] using f

end Ternary.BalanceExterior
