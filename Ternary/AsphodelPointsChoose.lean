import Ternary.AsphodelZonesFour

/-! Choose a single valid label at every occupied row. -/
namespace Ternary.AsphodelPoints
open Cycle Lift
set_option maxHeartbeats 16300000
set_option maxRecDepth 16306

open Lower Chart Plover Heron Pine Auk Brant
open Whiteneck Violetcap Specklewing
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelWitness AsphodelFuse
open AsphodelMove Topaza
variable {d : Nat} {L : List (Box d)} {b e : Box d} {v z : Window d}
variable {i j k l : Fin d} {t a : Ink} {R q : Nat}
open AsphodelTrace3
open AsphodelPair
open AsphodelAxis
open Lightwing (pickup pickup_cost)
open AsphodelOuter
open Goosefinch (scratches scratch_bound)
open AsphodelFlow
open AsphodelTotal
open AsphodelDock
open AsphodelCount
open AsphodelDepth
open AsphodelError
open AsphodelZones
theorem assign (h : Double L) (s : Seats L z b e) (R : Nat) (t : Ink) (i j : Fin d) :
    ∃ w : Fin d → Fin 4, ∀ k, LinkTwo L R z t i j k → painted L R t z i j k b e (w k) := by
  have step (k : Fin d) : ∃ u, LinkTwo L R z t i j k → painted L R t z i j k b e u := by
    by_cases p : LinkTwo L R z t i j k
    · obtain ⟨u,a⟩ := exists_colour h s p
      exact ⟨u,fun _ => a⟩
    exact ⟨0,fun a => False.elim (p a)⟩
  exact ⟨fun k => (step k).choose,fun k => (step k).choose_spec⟩

end Ternary.AsphodelPoints
