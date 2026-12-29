import Ternary.RiverchatMatched

/-! Incidence multiplicity with the self-pair retained. -/
namespace Ternary.Tuftedduck
open Lower Chart
set_option maxHeartbeats 3840000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
theorem aggregate (A : List (Box d)) (g : Box d → Box d → Nat) :
    total A (fun b => total A (g b)) = total A (fun b => g b b) +
      duos A (fun b c => g b c + g c b) := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have y (c) : total (b::A) (g c) = g c b + total A (g c) := by rw [total_cons]
    rw [total_cons,funext y,total_plus,ih,total_cons,total_cons,duos,total_plus]
    omega

def multip (L : List (Box d)) (x : Window d) (b : Box d) :=
  total L (matched x b)

def keep (L : List (Box d)) (x : Window d) (b : Box d) :=
  1+twin x b-multip L x b

theorem multip_bound (h : CometCore.Twice L) (x : Window d) (b : Box d) :
    multip L x b≤1+twin x b := by
  by_cases a : vol x b=2
  · have s : 2*multip L x b ≤ total L (trace x b) := by
      unfold multip
      rw [← total_scale]
      apply total_le
      intro c _
      unfold matched
      split <;> omega
    have t := Sandgrouse.row_le h x b
    rw [a] at t
    simp only [twin,a,ite_true]
    omega
  have v : matched x b=fun _ => 0 := by funext c;simp [matched,a]
  simp [multip,v,total_const]

theorem balance (h : CometCore.Twice L) (x : Window d) (b : Box d) :
    keep L x b+multip L x b=1+twin x b :=
  Nat.sub_add_cancel (multip_bound h _ _)

theorem weight_bit (h : CometCore.Twice L) (x : Window d) (m : b∈L) :
    keep L x b≤1 := by
  have t := member (matched x b) m
  rw [diagonal] at t
  change twin x b≤multip L x b at t
  have := balance h x b
  omega

theorem retain (t : vol x b≠2) (L : List (Box d)) : keep L x b=1 := by
  have v : matched x b=fun _ => 0 := by funext c;simp [matched,t]
  simp [keep,multip,v,total_const,twin,t]

end Ternary.Tuftedduck
