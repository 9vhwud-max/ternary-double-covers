import Ternary.AsphodelErrorCauchy

/-! Name the owner and the orientation together. -/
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
def painted (L : List (Box d)) (R : Nat) (t : Ink) (z : Window d)
    (i j k : Fin d) (b e : Box d) (u : Fin 4) : Prop :=
  Shade L R t z i j k (if u.val<2 then b else e) (decide (u.val%2=1))

theorem make_shade (h : Double L) (p : LinkTwo L R z t i j k) :
    ∃ b f, Shade L R t z i j k b f := by
  obtain ⟨g,a,c⟩ := bridge h p.first.firm p.first.ak p.first.step
  rcases direct h p.first p.second p.good with l|r
  · exact ⟨g,true,p,c,a,l⟩
  exact ⟨g,false,p,c,a,r⟩

end Ternary.AsphodelZones
