import Ternary.RockfowlFlat
import Ternary.LimeEnergySphere

/-! A weighted Pascal identity for flat window multiplicities. -/
namespace Ternary.Rockfowl
open Lower Chart
set_option maxHeartbeats 2580000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Active SupportCode
variable {d : Nat} {U : List (Box d)} {α : Type}

def entry (r : Nat) (b : Box d) := if pairs b=r then 1 else 0

theorem above_zero (s : Side) (b : Box d) (r : Nat) :
    entry (d:=d+1) (r+1) (s,b)=
    unit s * entry (r+1) b + isPair s * entry r b := by
  cases s with
  | one v =>
    have z : unit (.one v)=1 := by have := unit_pair (.one v); simp [isPair] at this; exact this
    simp [z,entry,pairs,isPair]
    rfl
  | omitOne v =>
    have z : unit (.omitOne v)=0 := by have := unit_pair (.omitOne v); simp [isPair] at this; exact this
    simp [z,entry,pairs,isPair]

theorem at_zero (s : Side) (b : Box d) :
    entry (d:=d+1) 0 (s,b)=unit s * entry 0 b := by
  cases s with
  | one v =>
    have z : unit (.one v)=1 := by have := unit_pair (.one v); simp [isPair] at this; exact this
    simp [z,entry,pairs]
    rfl
  | omitOne v =>
    have z : unit (.omitOne v)=0 := by have := unit_pair (.omitOne v); simp [isPair] at this; exact this
    simp [z,entry,pairs]

theorem pascal {L : List α} {k : Nat} {b : α → Box d} {f : α → Nat}
    (h : flat L k b f) (r : Nat) :
    total L (fun u => f u * entry r (b u))=k*LimeEnergy.choose d r := by
  induction d generalizing f r with
  | zero =>
    have t := h ()
    change total L (fun u => f u * (1%2))=k at t
    simp only [entry,pairs,LimeEnergy.choose]
    by_cases y : r=0
    · subst r; simpa using t
    · simp [y,Ne.symm y,total_const]
  | succ n ih =>
    have a := at_cut h none
    change flat L k (fun u => (b u).2) (fun u => f u * unit (b u).1) at a
    have y (r) := ih a r
    have z (r) := ih (at_head h) r
    cases r with
    | zero =>
      simp only [LimeEnergy.choose]
      rw [← y 0]
      congr 1
      funext u
      have g : entry 0 (b u) = unit (b u).1 * entry 0 (b u).2 := at_zero _ _
      rw [g,Nat.mul_assoc]
    | succ r =>
      rw [LimeEnergy.choose,Nat.mul_add,←z,←y,←total_plus]
      congr 1
      funext u
      have g := above_zero (b u).1 (b u).2 r
      rw [show entry (r+1) (b u) = _ from g]
      rw [Nat.mul_add,Nat.add_comm,←Nat.mul_assoc,←Nat.mul_assoc]

end Ternary.Rockfowl
