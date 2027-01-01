import Ternary.AsphodelPairRays

/-! Matching colours permit the very same destination. -/
namespace Ternary.AsphodelAxis
open Cycle Lift
set_option maxHeartbeats 16210000
set_option maxRecDepth 16216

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
theorem joint_destination (h : Double L) (hi : tick L v i=1) (hj : tick L v j=1)
    (hk : tick L v k=1) (ci : blemish L i k v=0) (cj : blemish L j k v=0)
    (co : colour L v i k=colour L v j k) :
    ∃ z, Ray L v z i k ∧ Ray L v z j k := by
  obtain ⟨in0,fi⟩ := sound_pair h hi hk ci
  obtain ⟨jn0,fj⟩ := sound_pair h hj hk cj
  obtain ⟨x,p⟩ := make_ray h in0 fi hi hk
  obtain ⟨y,r⟩ := make_ray h jn0 fj hj hk
  obtain ⟨a,ha⟩ := letter (tick_live hk)
  obtain ⟨b,hb,eb⟩ := coloured ha (gap_of p) (gap_of r) co
  exact ⟨_,to_gap p hb,to_gap r eb⟩

end Ternary.AsphodelAxis
