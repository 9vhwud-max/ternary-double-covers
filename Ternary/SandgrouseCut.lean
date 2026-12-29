import Ternary.SittellaPairs

/-! Parity of cuts on both odd and even supported rows. -/
namespace Ternary.Sandgrouse
open Lower Chart
set_option maxHeartbeats 4480000
set_option maxRecDepth 4486

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Hawkowl Forktail
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
open CometCore DawnCut
theorem pair_add (A : List (Box d)) (f g : Box d → Box d → Nat) :
    duos A (fun b c => f b c + g b c) = duos A f + duos A g := by
  induction A with
  | nil => rfl
  | cons b A ih => simp only [duos,total_plus,ih];omega

/-- The marked-edge parity need not be one. It occurs on the right. -/
theorem cut (h : Twice L) (P : Box d → Nat) (r : ∀ b, P b ≤ 1) (x : Window d) :
    (charge P L x + duos L (CometInd.repair P x))%2 = duos L (lit x)%2 := by
  let f (b c : Box d) := P b * lit x b c
  have e (b c : Box d) : f b c+f c b+CometInd.repair P x b c =
      lit x b c + 2*(P b*P c*lit x b c) := by
    have := r b; have := r c
    rcases (show P b=0 ∨ P b=1 by omega) with u|u <;>
      rcases (show P c=0 ∨ P c=1 by omega) with v|v <;>
        simp [f,CometInd.repair,u,v,litSwap x c b] <;> omega
  have t := congrArg (duos L) (funext fun b => funext (e b))
  rw [pair_add,pair_add L (lit x),Greenlet.twice] at t
  have g (b : Box d) : f b b=P b*oddHit x b := by unfold f;rw [lit,loop];rfl
  have k (b : Box d) : total L (f b)%2=0 := by
    unfold f
    rw [total_scale,Nat.mul_mod,row_even h,Nat.mul_zero]
  have v := totalMod L (fun b => total L (f b))
  rw [funext k,total_const,Nat.zero_mul,Tuftedduck.aggregate,funext g] at v
  unfold charge
  omega

end Ternary.Sandgrouse
