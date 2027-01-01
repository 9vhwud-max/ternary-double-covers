import Ternary.AsphodelColorsTransfer

/-! Transfer one ordered pair or pay for its local failure. -/
namespace Ternary.AsphodelColors
open Cycle Lift
set_option maxHeartbeats 15910000
set_option maxRecDepth 15916

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open scoped Classical
open Tigerfinch Topaza AsphodelLow AsphodelTap AsphodelSignal AsphodelRead
open AsphodelAlignment AsphodelOrigin AsphodelSpill
open AsphodelClash (localized)
open AsphodelWitness AsphodelFuse
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelTrigger
open AsphodelOpen
open AsphodelMarks
open AsphodelPaths
open AsphodelHome
open AsphodelCost
open AsphodelCouple
open AsphodelReverse
open AsphodelFork
open AsphodelShade
open AsphodelFans
open AsphodelPin
open Lightwing (pickup pickup_cost)
open Goosefinch (scratches scratch_bound)
open AsphodelBridge
theorem selected_pair (h : Double L) (R q : Nat) (v : Window d) (i k : Fin d) :
    q*(slot L R v k * slot L R v i) ≤
      q*claim L R q i k v + q*blemish L i k v + slot L R v k * rowLoss L i v := by
  by_cases hi : 0<slot L R v i
  case neg => simp [Nat.eq_zero_of_not_pos hi]
  by_cases hk : 0<slot L R v k
  case neg => simp [Nat.eq_zero_of_not_pos hk]
  obtain ⟨ti,si,li⟩ := slot_data hi
  obtain ⟨tk,sk,lk⟩ := slot_data hk
  rw [si,sk,Nat.one_mul,Nat.mul_one,Nat.one_mul]
  by_cases g : rowLoss L i v ≤ q
  case neg => omega
  by_cases e : blemish L i k v=0
  · obtain ⟨ne,f⟩ := sound_pair h ti tk e
    obtain ⟨z,p⟩ := make_ray h ne f ti tk
    have a := Nat.mul_le_mul_left q (read_ray p g lk li)
    omega
  have a := Nat.mul_le_mul_left q (Nat.one_le_iff_ne_zero.mpr e)
  omega

end Ternary.AsphodelColors
