import Ternary.TagPairsRemaining

/-! Two possible corners off a missing permutation. -/
namespace Ternary.TagAssign
open Cycle Lift
set_option maxHeartbeats 8000000
set_option maxRecDepth 8006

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
theorem inj {p : Match} (m : distinct p) {x y : Hue}
    (e : banned p x=banned p y) : x=y := by
  obtain ⟨a,b,c⟩ := p
  unfold distinct at m
  revert a b c x y
  decide +kernel

theorem different (a : Hue) : alt a true≠alt a false := by
  intro p
  exact Bool.false_ne_true (alt_inj _ _ _ p.symm)

theorem cover {p : Match} (m : distinct p) (a b : Hue) :
    b=banned p a ∨ b=banned p (alt a false) ∨ b=banned p (alt a true) := by
  have k (x y z t : Hue) (r : x≠y) (s : x≠z) (u : y≠z) :
      t=x ∨ t=y ∨ t=z := by revert x y z t; decide
  exact k _ _ _ _ (fun e => away _ false (inj m e.symm))
    (fun e => away _ true (inj m e.symm)) (fun e => different a (inj m e.symm))

theorem cross {p : Match} (m : distinct p) {a b x : Hue}
    (r : x≠a) (s : b≠banned p a) (u : b≠banned p x) :
    (x=alt a false ∧ b=banned p (alt a true)) ∨
    (x=alt a true ∧ b=banned p (alt a false)) := by
  have n := alternatives a x r
  have e := cover m a b
  grind

end Ternary.TagAssign
