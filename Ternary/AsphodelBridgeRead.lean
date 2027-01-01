import Ternary.AsphodelPinExceptions

/-! Read the selected arrival at the original letter. -/
namespace Ternary.AsphodelBridge
open Cycle Lift
set_option maxHeartbeats 15900000
set_option maxRecDepth 15906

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
noncomputable def claim (L : List (Box d)) (R q : Nat) (i k : Fin d) (v : Window d) :=
  sum3 (fun a => pickup k a (fun z => arrival L R q a z i k) v)

theorem read_ray (p : Ray L v z i k) (g : rowLoss L i v≤q)
    (hk : latch L R k v=1) (hi : latch L R i v=1) :
    1≤claim L R q i k v := by
  obtain ⟨a,t,ha,_,rfl⟩ := p.step
  have hv : child (child v k t) k a=v := by
    rw [child,child,put_twice,←ha,put_back]
  have he : Chosen L R q a (child v k t) i k := by
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · rw [hv]; exact p
    · rw [hv]; exact g
    · rw [child,unchanged]; exact hk
    · rw [hv]; exact hi
  apply Nat.le_trans _ (one3 (fun a => pickup k a (fun z => arrival L R q a z i k) v) a)
  rw [pickup,ite_eq_left ha]
  apply Nat.le_trans _ (one3 (fun t => arrival L R q a (child v k t) i k) t)
  rw [AsphodelReverse.arrival,yes he]
  exact Nat.le_refl _

end Ternary.AsphodelBridge
