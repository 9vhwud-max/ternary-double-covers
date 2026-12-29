import Ternary.TuftedduckKeep

/-! Transfer equality for any weight constant across matched pairs. -/
namespace Ternary.Tuftedduck
open Lower Chart
set_option maxHeartbeats 3840000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def pairSum (L : List (Box d)) (x : Window d) (f : Box d → Nat) :=
  duos L (fun b c => f b*matched x b c)

def kept (L : List (Box d)) (x : Window d) (f : Box d → Nat) :=
  fun b => f b*keep L x b

theorem transfer (h : CometCore.Twice L) (x : Window d) (f : Box d → Nat)
    (a : ∀ b c, matched x b c≠0 → f b=f c) :
    total L (kept L x f)+2*pairSum L x f=total L f := by
  have u (b c : Box d) : f b*matched x b c + f c*matched x c b =
      2*(f b*matched x b c) := by
    rw [symmetry x c b]
    by_cases w : matched x b c=0
    · simp [w]
    rw [a b c w];omega
  have r := aggregate L (fun b c => f b*matched x b c)
  simp only [u,total_scale,diagonal,scale] at r
  have s (b) : kept L x f b + f b * total L (matched x b) = f b + f b*twin x b := by
    change f b*keep L x b+f b*multip L x b=_
    rw [← Nat.mul_add,balance h,Nat.mul_add,Nat.mul_one]
  have z := congrArg (total L) (funext s)
  rw [total_plus,total_plus] at z
  unfold pairSum
  omega

theorem smaller (h : CometCore.Twice L) (s : Inside y x) :
    total L (kept L x (vol y))+2*pairSum L x (vol y)=total L (vol y) :=
  transfer h x _ (fun _ _ => same_mass s)

end Ternary.Tuftedduck
