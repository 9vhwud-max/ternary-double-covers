import Ternary.SunjayPoint

/-! The original box indicator agrees with the recorded bit word. -/
namespace Ternary.Snowjay
open Cycle Lift
set_option maxHeartbeats 7150000
set_option maxRecDepth 7156

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay
open Sandjay
open Kitejay
open Sunjay
open Waterjay (coord)

def bit : Side → Bool
  | .one _ => true
  | .omitOne _ => false

def word (b : Box d) : Colors d := fun i => Amberwing.tag (coord b i)

def form (b : Box d) : Bits d := fun i => bit (coord b i)

def input : {n : Nat} → Colors n → Point n
  | 0,_ => ()
  | _+1,x => (x 0,input (cut x))

theorem side (s : Side) (a : Hue) :
    s.hit a = if decide (a=Amberwing.tag s)=bit s then 1 else 0 := by
  cases s <;> rename_i c <;> revert a c <;> decide

theorem full_iff (b : Box d) (x : Colors d) :
    hit b (input x)=1 ↔ observe (word b) x=form b := by
  induction d with
  | zero => exact ⟨fun _ => funext fun i => Fin.elim0 i,fun _ => rfl⟩
  | succ d ih =>
    simp only [input,hit,side]
    constructor
    · intro p
      split at p
      · rename_i q
        rw [Nat.one_mul] at p
        have y := (ih b.2 (cut x)).mp p
        funext i
        cases i using Fin.cases with
        | zero => exact q
        | succ i => exact congrFun y i
      simp at p
    intro e
    have q : decide (x 0=Amberwing.tag b.1)=bit b.1 := congrFun e 0
    have y : observe (word b.2) (cut x)=form b.2 := by
      funext i
      exact congrFun e i.succ
    rw [ite_eq_left q,Nat.one_mul,(ih _ _).mpr y]

theorem binary (b : Box d) (x : Point d) : hit b x=0 ∨ hit b x=1 := by
  induction d with
  | zero => exact .inr rfl
  | succ d ih =>
    rw [hit,side]
    rcases ih b.2 x.2 with r|r <;> rw [r] <;> split <;> simp

theorem works (b : Box d) (x : Colors d) :
    dotAt (form b) (observe (word b) x)=hit b (input x) := by
  rcases binary b (input x) with m|m
  · have p : observe (word b) x≠form b := fun e => by
      have y := (full_iff b x).mpr e
      omega
    rw [dark p,m]
  rw [(full_iff b x).mp m,lit,m]

end Ternary.Snowjay
