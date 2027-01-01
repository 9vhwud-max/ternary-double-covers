import Ternary.AsphodelAxisLink

/-! Capture a simultaneous arrival from the original site. -/
namespace Ternary.AsphodelOuter
open Cycle Lift
set_option maxHeartbeats 16220000
set_option maxRecDepth 16226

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
noncomputable def entry (L : List (Box d)) (R : Nat) (t : Ink) (i j k : Fin d)
    (z : Window d) := test (LinkTwo L R z t i j k)

noncomputable def capture (L : List (Box d)) (R : Nat) (v : Window d) : Triple d :=
  fun i j k => sum3 (fun t => pickup k t (entry L R t i j k) v)

theorem at_source (p : Ray L v z i k) (r : Ray L v z j k) (g : blemish L i j v=0)
    (a : latch L R k v=1) (b : slot L R v i=1) (c : slot L R v j=1) :
    1≤capture L R v i j k := by
  obtain ⟨t,w,ht,_,rfl⟩ := p.step
  apply Nat.le_trans _ (one3 (fun t => pickup k t (entry L R t i j k) v) t)
  rw [pickup,ite_eq_left ht]
  apply Nat.le_trans _ (one3 (fun w => entry L R t i j k (child v k w)) w)
  rw [entry,yes (link_at p r g a b c ht)]
  exact Nat.le_refl _

end Ternary.AsphodelOuter
