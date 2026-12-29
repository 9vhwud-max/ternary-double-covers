import Ternary.MangotreeLocal

/-! A closed-form bound for any binary choice per vertex and coordinate. -/
namespace Ternary.Mangotree
open Lower Chart
set_option maxHeartbeats 4180000
set_option maxRecDepth 4186

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}

open Chart.Step

noncomputable def tariff (r : Layout d) (b c : Box d) := sumI (fun i => cost r i b c)

theorem table (r : Layout d) (b c : Box d) :
    tariff r b c=2*Skatebird.price (fixed r) b c := by
  unfold tariff Skatebird.price
  rw [←sumI_mul]
  exact congrArg sumI (funext fun i => (formula r i b c).symm)

theorem scale (L : List (Box d)) (f : Box d → Box d → Nat) (k : Nat) :
    duos L (fun b c => k*f b c)=k*duos L f := by
  induction L with
  | nil => simp [duos]
  | cons b L ih => rw [duos,duos,total_scale,ih,Nat.mul_add]

theorem static_bound (h : Double L) (r : Layout d) :
    12*4^d ≤ 6*(2^d*L.length)+duos L (tariff r) := by
  have t := routing h (fixed r)
  have a : tariff r=fun b c => 2*Skatebird.price (fixed r) b c := funext fun b => funext (table r b)
  rw [a,scale]
  omega

theorem sufficient (h : Double L) (r : Layout d)
    (t : duos L (tariff r)≤6*(2^d*L.length)) : 2^d≤L.length := by
  have k := static_bound h r
  have e : 4^d=2^d*2^d := by rw [←Nat.mul_pow]
  rw [e] at k
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (by decide : 0<2) (n:=d))
  omega

end Ternary.Mangotree
