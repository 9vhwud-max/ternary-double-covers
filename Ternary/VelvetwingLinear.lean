import Ternary.RedheadLeakage

/-! Even line sums for the marks of any class. -/
namespace Ternary.Velvetwing
open Lower Chart
set_option maxHeartbeats 4380000
set_option maxRecDepth 4386

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola Forktail Stoneturner Saltator Frogmouth
variable {d : Nat} {x y : Window d} {a b c : Box d} {L A B : List (Box d)}
variable {s t : Side} {u : Cut} {k : Nat}
open Chart.Step Mangotree Duskywing Coppersmith Crestedlark Turnstone
open Redhead
def Linear : {n : Nat} → (Window n → Nat) → Prop
  | 0,_ => True
  | n+1,f => (∀ y : Window n, quad (fun u => f (u,y))%2=0) ∧
              ∀ u : Cut, Linear (fun y : Window n => f (u,y))

theorem plus {f g : Window d → Nat} (a : Linear f) (b : Linear g) :
    Linear (fun x => f x + g x) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    rw [Linear] at a b ⊢
    refine ⟨?_,fun u => ih (a.2 u) (b.2 u)⟩
    intro y
    have := a.1 y
    have := b.1 y
    simp only [quad] at *
    omega

theorem single (b : Box d) (k : Nat) : Linear (fun y => k*oddHit y b) := by
  induction d generalizing k with
  | zero => trivial
  | succ d ih =>
    obtain ⟨s,b⟩ := b
    have z (u : Cut) (y : Window d) :
        oddHit (d:=d+1) (u,y) (s,b)=overlap u s%2*oddHit y b := by
      unfold oddHit
      change (overlap u s*vol y b)%2=_
      rw [Nat.mul_mod]
      rcases (show overlap u s%2=0 ∨ overlap u s%2=1 by omega) with w|w <;> simp [w]
    rw [Linear]
    constructor
    · intro y
      have g : quad (fun u => overlap u s%2)=2 := by clear z;cases s <;> rename_i j <;> revert j <;> decide +kernel
      simp only [z,quad,←Nat.mul_add,←Nat.add_mul]
      unfold quad at g
      rw [g,Nat.mul_left_comm k 2]
      omega
    intro u
    simp only [z,←Nat.mul_assoc]
    exact ih b _

theorem class_linear (L : List (Box d)) (f : Box d → Nat) :
    Linear (CometInd.charge f L) := by
  induction L with
  | nil =>
    have t (n : Nat) : Linear (fun _ : Window n => 0) := by
      induction n with
      | zero => trivial
      | succ n m => rw [Linear];exact ⟨fun _ => rfl,fun _ => m⟩
    exact t d
  | cons b L j => exact plus (single b (f b)) j

end Ternary.Velvetwing
