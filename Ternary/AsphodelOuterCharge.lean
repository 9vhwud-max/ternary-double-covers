import Ternary.AsphodelOuterSource

/-! A failed pair is charged with the third receipt attached. -/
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
theorem each_triple (h : Double L) (R : Nat) (v : Window d) (i j k : Fin d) :
    joint L R v i j k ≤ capture L R v i j k + blemish L i j v * slot L R v k +
      blemish L i k v * slot L R v j + blemish L j k v * slot L R v i := by
  by_cases x : 0<slot L R v i
  case neg => simp [joint,Nat.eq_zero_of_not_pos x]
  by_cases y : 0<slot L R v j
  case neg => simp [joint,Nat.eq_zero_of_not_pos y]
  by_cases z : 0<slot L R v k
  case neg => simp [joint,Nat.eq_zero_of_not_pos z]
  obtain ⟨hi,si,_⟩ := slot_data x
  obtain ⟨hj,sj,_⟩ := slot_data y
  obtain ⟨hk,sk,lk⟩ := slot_data z
  simp only [joint,si,sj,sk,Nat.mul_one,Nat.one_mul]
  split
  next co =>
    by_cases gi : blemish L i k v=0
    case neg => omega
    by_cases gj : blemish L j k v=0
    case neg => omega
    by_cases g : blemish L i j v=0
    case neg => omega
    obtain ⟨_,p,r⟩ := joint_destination h hi hj hk gi gj co
    have a := at_source p r g lk si sj
    omega
  exact Nat.zero_le _

end Ternary.AsphodelOuter
