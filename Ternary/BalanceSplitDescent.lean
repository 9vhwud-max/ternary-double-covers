import Ternary.BalanceLockSharpness

/-! Projected balanced slots survive slicing. -/
namespace Ternary.BalanceSplit
open Cycle Lift
set_option maxHeartbeats 8130000
set_option maxRecDepth 8136

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)
open Rushjay (Cap)
open Suncrest (source)
open TagCore (Matches CoreCap)
open TagLift (Selection free bonus Lifts promote)
open Bronzejay (Atlas Six Twice pair_only)
open TagCrowd (number)
theorem descend {W : Atlas (d+1)} {L : List (Box (d+1))} (p : TagSix.Inside L W)
    (h : TagSix.Balanced L W) (i : Fin (d+1)) (x : Hue) :
    ∃ V, TagSix.Inside (restrictList L i x) V ∧ TagSix.Balanced (restrictList L i x) V := by
  refine ⟨fun t => TagCore.cut (W t) i,?_,?_⟩
  · intro b q
    obtain ⟨c,t,rfl⟩ := source q
    obtain ⟨u,e⟩ := p c t
    exact ⟨u,TagCore.restricts e i x⟩
  exact fun j f => h _ (Suncrest.lift f)

theorem all_full {W : Atlas d} {L : List (Box d)} (p : TagSix.Inside L W)
    (h : TagSix.Balanced L W) (c : Double L) (v : ∀ i, Full L i) :
    3*2^d≤2*L.length := by
  apply BalanceLock.boxes (W:=W) c (fun i => h i (v i))
  intro b q
  obtain ⟨t,e⟩ := p b q
  exact ⟨t,TagCore.same v e⟩

end Ternary.BalanceSplit
