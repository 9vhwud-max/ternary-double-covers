import Ternary.TagLinksCells

/-! A single exact cover separates the criteria. -/
namespace Ternary.TagLinks
open Cycle Lift
set_option maxHeartbeats 7720000
set_option maxRecDepth 7726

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
open TagTrial (Both)
open TagExample (W boxes pack belongs tags cover inside balanced)

theorem profile :
    Shows 0 1 2 2 ∧ Shows 0 2 2 2 ∧ Shows 1 2 2 2 ∧ Shows 0 3 1 2 := by
  unfold Shows
  decide +kernel

theorem weights (p : Fin 4 → Bias) : ¬Criterion boxes p :=
  TagComparison.conflict (by decide : (0:Fin 4)<1) (by decide : (0:Fin 4)<3)
    (square profile.1) (square profile.2.2.2) (by decide) p

theorem paths (e : Colors 4) : ¬Stonjay.Routed boxes e :=
  TagTrial.triangle (by decide : (0:Fin 4)≠1) (by decide : (0:Fin 4)≠2)
    (by decide : (1:Fin 4)≠2) (square profile.1) (square profile.2.1)
    (square profile.2.2.1) e

theorem matrices : ¬MatrixAt (fun c => c∈boxes) 0 1 :=
  TagTrial.impossible (side profile.1)

theorem separation :
    Double boxes ∧ Bronzejay.Uses boxes W ∧ Bronzejay.Balanced W ∧
    (∀ p, ¬Criterion boxes p) ∧ (∀ e, ¬Stonjay.Routed boxes e) ∧
    ¬MatrixAt (fun c => c∈boxes) 0 1 :=
  ⟨cover,inside,balanced,weights,paths,matrices⟩

end Ternary.TagLinks
