import Ternary.WaxwingTriangle

/-! Actual counts of common marks as scaled dyadic numbers. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

def common (s t : Side) : Nat :=
  shows none s*shows none t+shows (some 0) s*shows (some 0) t+
  shows (some 1) s*shows (some 1) t+shows (some 2) s*shows (some 2) t

def link (a b : Box d) : Nat := census 1 1 (fun w => mark w a*mark w b)

theorem step (a b : Box (d+1)) :
    link a b=common a.1 b.1*link a.2 b.2 := by
  unfold link
  rw [census]
  have e (u : Cut) :
      (fun w => mark (d:=d+1) (u,w) a*mark (d:=d+1) (u,w) b)=
      fun w => shows u a.1*shows u b.1*(mark w a.2*mark w b.2) := by
    funext w;rw [peel,peel];ac_rfl
  simp only [e,census_add,census_mul,Nat.one_mul,common,Nat.add_mul]
  omega

theorem same_weight (s t : Side) (e : zed s=zed t) :
    common s t=1 ∨ common s t=2 := by
  cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem scaled (s t u : Side) (e : zed s=zed t) (g : zed s=zed u) :
    common s t*common s u≤2*common t u := by
  cases s <;> cases t <;> cases u <;> rename_i i j k <;> revert i j k <;> decide +kernel

theorem flip (a b : Box d) : link a b=link b a := by
  unfold link;apply congrArg (census 1 1);funext w;exact Nat.mul_comm _ _

theorem unit (h : Same a b) : Dyadic (2^d) (link a b) := by
  induction d with
  | zero => exact ⟨0,rfl⟩
  | succ d ih =>
    obtain ⟨k,u⟩ := ih (a:=a.2) (b:=b.2) (fun i => h i.succ)
    rw [step,Nat.pow_succ]
    rcases same_weight a.1 b.1 (h 0) with e|e
    · refine ⟨k+1,?_⟩
      rw [e,Nat.one_mul,Nat.pow_succ,Nat.mul_right_comm,u]
    refine ⟨k,?_⟩
    rw [e,Nat.mul_left_comm,u,Nat.mul_comm]

end Ternary.Waxwing
