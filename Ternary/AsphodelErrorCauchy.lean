import Ternary.AsphodelErrorCoincidence

/-! A common estimate for four disjoint classes. -/
namespace Ternary.AsphodelError
open Cycle Lift
set_option maxHeartbeats 16280000
set_option maxRecDepth 16286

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
theorem four_classes (f : Fin d → Nat) (p : Fin d → Fin 4) (D : Fin d → Fin d → Nat)
    (a : ∀ k l, p k=p l → f k*f l ≤ D k l) :
    (sumI f)^2≤4*sumI (fun k => sumI (D k)) := by
  have b := AsphodelDepth.four (fun u => sumI (bucket f p u))
  rw [distribute] at b
  apply Nat.le_trans b
  apply Nat.mul_le_mul_left
  have e (u : Fin 4) : (sumI (bucket f p u))^2 =
      sumI (fun k => sumI (fun l => bucket f p u k * bucket f p u l)) := by
    simp only [sumI_mul,axis_mul,Nat.pow_two]
  simp only [e]
  rw [across (fun u k => sumI (fun l => bucket f p u k * bucket f p u l))]
  apply sumI_mono
  intro k
  rw [across (fun u l => bucket f p u k * bucket f p u l)]
  apply sumI_mono
  intro l
  rw [same_bucket]
  split
  next g => exact a k l g
  exact Nat.zero_le _

end Ternary.AsphodelError
