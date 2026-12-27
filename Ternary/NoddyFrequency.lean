import Ternary.NoddyTangent

/-! Average the stronger small-frequency bound over singleton incidences. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open DawnMix SupportCode Active Active.Refine Active.Refine.Foot
open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Carrier
open Beacon CometInd NovaDistance Quartz Tide
variable {d : Nat} {A M : List (Box d)} {x : Window d} {b c : Box d}

private theorem one_row (A : List (Box d)) (b : Box d) {D u : Nat}
    (a : D*total A (Tide.shared b) ≤ flanks b*u) :
    D*total A (Tide.edge b) ≤ 2^d*u := by
  by_cases nz : 0 < flanks b
  · have e := total_le A (fun c => flanks b*edge b c) (fun c => 2^d*Tide.shared b c)
      (fun c _ => Tide.charge b c)
    rw [total_scale,total_scale] at e
    apply Nat.le_of_mul_le_mul_left _ nz
    rw [Nat.mul_left_comm,Nat.mul_left_comm (flanks b) (2^d)]
    refine Nat.le_trans (Nat.mul_le_mul_left _ e) ?_
    rw [Nat.mul_left_comm D];exact Nat.mul_le_mul_left _ a
  have e : Tide.edge b=(fun _ => 0) := by
    funext c
    have := Tide.distances b c
    rw [Tide.edge,Tide.noneShared (by omega),Nat.zero_mul]
  rw [e,total_const,Nat.zero_mul,Nat.mul_zero]
  exact Nat.zero_le _

theorem local_ledger (p : FlareCut.Balanced A) (h : Fills A M) {D : Nat} (cost : Box d → Nat)
    (a : ∀ b ∈ A, D*total A (Tide.shared b) ≤ flanks b*cost b) :
    D*(24*(2^d+1)+9*A.length) ≤
      D*(24*(A.length+M.length+total M bonus)+9*total A bonus)+total A cost := by
  have e := total_le A (fun b => D*total A (Tide.edge b)) (fun b => 2^d*cost b)
    (fun b g => one_row _ _ (a b g))
  rw [total_scale,total_scale,Tide.doubleCount] at e
  have u := congrArg (total A) (funext (fun b : Box d => Tide.self b))
  rw [total_plus,total_scale,total_const] at u
  have t := price_one p h
  have v : 2^d*(24*(2^d+1)+9*A.length) ≤
      2^d*(24*(A.length+M.length+total M bonus)+9*total A bonus)+
      (2*Tide.energy A+total A (fun b => Tide.edge b b)) := by
    rw [Nat.mul_add (2^d) (24*_ ) _,Nat.mul_add (2^d) (24*_ ) _]
    simp only [Nat.mul_left_comm (2^d) 24,Nat.mul_left_comm (2^d) 9]
    omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  have w := Nat.mul_le_mul_left D v
  rw [Nat.mul_add D] at w
  rw [Nat.mul_left_comm,Nat.mul_add (2^d) (D*_) _,Nat.mul_left_comm (2^d) D]
  omega

theorem frequencies (p : FlareCut.Balanced A) (h : Fills A M) {k : Nat}
    (a : ∀ i, total A (fun b => Tide.unit (axis b i)) ≤ k) :
    24*(2^d+1)+9*total A other ≤
      24*(A.length+M.length+total M bonus)+k*total A other := by
  have t := local_ledger p h (D:=1) (fun b => k*other b) (by
    intro b _
    by_cases z : bonus b=1
    · have e (i) : Tide.unit (axis b i)=0 := by
        obtain ⟨v,q⟩ := (Quartz.complete _).mp z i
        rw [q];exact (by decide : ∀ j, Tide.unit (.omitOne j)=0) v
      simp [Tide.mean,e,sumI_zero]
    have u : other b=1 := by unfold other bonus at *;split at z <;> simp_all
    rw [Nat.one_mul,u,Nat.mul_one,Nat.mul_comm,Tide.mean,Tide.flanks,←sumI_mul]
    apply sumI_mono;intro i;rw [Nat.mul_comm k];exact Nat.mul_le_mul_left _ (a i))
  rw [total_scale] at t
  have := countOther A;omega

end Ternary.Noddy
