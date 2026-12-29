import Ternary.TuftedduckTransfer

/-! After simultaneous erasure both mod-four mass and the slice test survive. -/
namespace Ternary.Tuftedduck
open Lower Chart
set_option maxHeartbeats 3840000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Riverchat
open Active.Refine.Foot.Offset.Carrier
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def raw (x : Window d) (b : Box d) := cost (vol x b)

theorem at_two {f : Box d → Nat} (u : ∀ b, vol x b=2 → f b=2) :
    pairSum L x f=2*duos L (matched x) := by
  have t (b c : Box d) : f b*matched x b c = 2*matched x b c := by
    by_cases q : vol x b=2
    · rw [u b q]
    simp [matched,q]
  simp only [pairSum,t,scale]

theorem start (h : Double L) (x : Window d) :
    total L (kept L x (vol x)) % 4=2 := by
  have t := smaller (x:=x) (y:=x) (Sandgrouse.partial_of_full h) (fun _ => Nat.le_refl _)
  rw [at_two (fun _ u => u)] at t
  have := double_mod h x
  omega

theorem slice_test (h : CometCore.Twice L) (x : Window d) (b : Box d)
    (u : kept L x (vol x) b % 4=2) :
    ∃ g : Box d → Nat, g b%2=1 ∧ (∀ a, kept L x (vol x) a%4=0 → g a%2=0) ∧
      total L g%2=0 := by
  have sb : vol x b%4=2 ∧ keep L x b%2=1 := by
    unfold kept at u
    by_cases t : vol x b=2
    · rw [t] at u;omega
    rw [retain t,Nat.mul_one] at u
    rw [retain t]
    exact ⟨u,rfl⟩
  obtain ⟨y,e,w,p⟩ := slice_inside x b sb.1
  refine ⟨kept L x (vol y),?_,?_,?_⟩
  · rw [kept,Nat.mul_mod,e,sb.2]
  · intro a t
    unfold kept at t ⊢
    by_cases v : vol x a=2
    · rw [v] at t
      rw [Nat.mul_mod,show keep L x a %2=0 by omega]
      simp
    rw [retain v,Nat.mul_one] at t ⊢
    exact p a t
  have := smaller h w
  have := CometCore.even h y
  omega

end Ternary.Tuftedduck
