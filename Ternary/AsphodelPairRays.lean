import Ternary.AsphodelPairMajority

/-! Reconstruct a ray with the prescribed gap. -/
namespace Ternary.AsphodelPair
open Cycle Lift
set_option maxHeartbeats 16200000
set_option maxRecDepth 16206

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
theorem gap_of (p : Ray L v z i k) : ∃ a, Gap L v i k a := by
  obtain ⟨x,y,hx,ne,e⟩ := p.step
  refine ⟨y,?_,?_⟩
  · rw [hx]
    exact fun a => ne (Option.some.inj a.symm)
  rw [e]; exact p.hole

theorem to_gap (p : Ray L v z i k) (g : Gap L v i k a) :
    Ray L v (child v k a) i k := by
  obtain ⟨x,hx⟩ := letter (tick_live p.ak)
  exact ⟨p.ik,p.ai,p.ak,⟨x,a,hx,fun h => g.1 (by rw [hx,h]),rfl⟩,p.firm,g.2⟩

end Ternary.AsphodelPair
