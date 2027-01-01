import Ternary.AsphodelZonesOrient

/-! Four labels suffice at any occupied destination. -/
namespace Ternary.AsphodelZones
open Cycle Lift
set_option maxHeartbeats 16290000
set_option maxRecDepth 16296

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
theorem exists_colour (h : Double L) (s : Seats L z b e) (p : LinkTwo L R z t i j k) :
    ∃ u, painted L R t z i j k b e u := by
  obtain ⟨g,f,p⟩ := make_shade h p
  rcases (in_seats s).mp p.here with rfl|rfl
  · cases f
    · exact ⟨0,p⟩
    exact ⟨1,p⟩
  cases f
  · exact ⟨2,p⟩
  exact ⟨3,p⟩

end Ternary.AsphodelZones
