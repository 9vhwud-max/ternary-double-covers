import Ternary.TideRows

/-! The distance price is paid only on odd windows. The resulting
inequality puts a numerical constraint on actual co-marks, without
a bound on dimension, list size or singleton frequency. -/
namespace Ternary.Tide
open Lower Chart DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

private theorem restrictVertex (A : List (Box d)) (F : Box d → Nat) (x : Window d) :
    total (atPoint A x) F = total A (fun b => oddHit x b * F b) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    unfold atPoint at *
    by_cases m : oddHit x b = 1
    · simp [m,ih]
    have z : oddHit x b=0 := by unfold oddHit at *;omega
    simp [z,ih]

private theorem restrictEdge (A : List (Box d)) (G : Box d → Box d → Nat) (x : Window d) :
    duos (atPoint A x) G = duos A (fun b c => oddHit x b * oddHit x c * G b c) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    by_cases m : oddHit x b=1
    · have t : atPoint (b::A) x = b::atPoint A x := by simp [atPoint,m]
      simp only [t,duos,restrictVertex,ih,m,Nat.one_mul]
    have z : oddHit x b=0 := by unfold oddHit at *;omega
    have t : atPoint (b::A) x = atPoint A x := by simp [atPoint,z]
    simp [t,duos,z,ih,total_const]

theorem localBound (p : FlareCut.Balanced A) (x : Window d) :
    16*(dark x*pressure A x) ≤ 16*(dark x*count A x)+
      2*duos A (fun b c => 2^span b c*(dark x*(oddHit x b * oddHit x c))) := by
  have k := localPrice p 8 (fun _ => 16) (fun b c => 2*2^span b c)
    (fun b _ c _ => by have := tangent 2 (span b c);omega) x
  rw [rent,total_const,point_size,restrictEdge] at k
  have t := Nat.le_trans k (Nat.add_le_add_left (Nat.div_le_self _ _) _)
  have e := Nat.mul_le_mul_left (dark x) t
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm (dark x) 16,←duos_scale] at e
  rw [←duos_scale]
  refine Nat.le_trans e (Nat.add_le_add_left ?_ _)
  apply duos_le;intro b _ c _
  exact Nat.le_of_eq (by ac_rfl)

theorem pressureBound (p : FlareCut.Balanced A) :
    16*demand A + 16*(2^d*total A bonus) ≤ 16*(2^d*A.length)+2*energy A := by
  have t := census_mono 1 1 (localBound p)
  rw [census_mul,census_add,census_mul,census_mul,
    allPairs (fun x b c => 2^span b c*(dark x*(oddHit x b * oddHit x c)))] at t
  simp only [census_mul] at t
  simp only [Nat.mul_comm (2^span _ _)] at t
  have := marks A
  unfold energy edge joint demand
  omega

theorem price (p : FlareCut.Balanced A) (h : Fills A M) :
    24*(2^d*(2^d+1)) + 4*(2^d*A.length) ≤
      24*(2^d*(A.length+M.length+total M bonus)) + 4*(2^d*total A bonus) + energy A := by
  have := fillPrice p h
  have := pressureBound p
  have := transfer A
  simp only [Nat.mul_add,Nat.mul_one] at *
  omega

end Ternary.Tide
