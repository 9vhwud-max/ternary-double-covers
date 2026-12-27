import Ternary.NoddyInduct
import Ternary.TideAverage

/-! A different tangent of the distance price, retaining the odd-window weighting. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz Tide
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

private theorem marked_rows (A : List (Box d)) (F : Box d → Nat) (x : Window d) :
    total (atPoint A x) F = total A (fun b => oddHit x b * F b) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    unfold atPoint at *
    by_cases m : oddHit x b = 1
    · simp [m,ih]
    have z : oddHit x b=0 := by unfold oddHit at *;omega
    simp [z,ih]

private theorem marked_edges (A : List (Box d)) (G : Box d → Box d → Nat) (x : Window d) :
    duos (atPoint A x) G = duos A (fun b c => oddHit x b * oddHit x c * G b c) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    by_cases m : oddHit x b=1
    · have t : atPoint (b::A) x = b::atPoint A x := by simp [atPoint,m]
      simp only [t,duos,marked_rows,ih,m,Nat.one_mul]
    have z : oddHit x b=0 := by unfold oddHit at *;omega
    have t : atPoint (b::A) x = atPoint A x := by simp [atPoint,z]
    simp [t,duos,z,ih,total_const]

theorem small_tangent (p : FlareCut.Balanced A) (x : Window d) :
    8*(dark x*pressure A x) ≤ 4*(dark x*count A x)+
      2*duos A (fun b c => 2^span b c*(dark x*(oddHit x b * oddHit x c))) := by
  have k := localPrice p 4 (fun _ => 4) (fun b c => 2*2^span b c)
    (fun b _ c _ => by have := tangent 1 (span b c);omega) x
  rw [rent,total_const,point_size,marked_edges] at k
  have t := Nat.le_trans k (Nat.add_le_add_left (Nat.div_le_self _ _) _)
  have e := Nat.mul_le_mul_left (dark x) t
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm (dark x) 4,←duos_scale] at e
  rw [←duos_scale]
  refine Nat.le_trans e (Nat.add_le_add_left ?_ _)
  apply duos_le;intro b _ c _
  exact Nat.le_of_eq (by ac_rfl)

theorem local_pressure (p : FlareCut.Balanced A) :
    8*Tide.demand A + 4*(2^d*total A bonus) ≤ 4*(2^d*A.length)+2*Tide.energy A := by
  have t := census_mono 1 1 (small_tangent p)
  rw [census_mul,census_add,census_mul,census_mul,
    allPairs (fun x b c => 2^span b c*(dark x*(oddHit x b * oddHit x c)))] at t
  simp only [census_mul] at t
  simp only [Nat.mul_comm (2^span _ _)] at t
  have := Tide.marks A
  unfold Tide.energy Tide.edge Tide.joint Tide.demand
  omega

theorem price_one (p : FlareCut.Balanced A) (h : Fills A M) :
    12*(2^d*(2^d+1)) + 4*(2^d*A.length) ≤
      12*(2^d*(A.length+M.length+total M bonus)) + 4*(2^d*total A bonus) + Tide.energy A := by
  have := fillPrice p h
  have := local_pressure p
  have := Tide.transfer A
  simp only [Nat.mul_add,Nat.mul_one] at *
  omega

end Ternary.Noddy
