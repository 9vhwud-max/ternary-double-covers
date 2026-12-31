import Ternary.TreejayPass

/-! A recursively checked condition on all active pairs of coordinates. -/
namespace Ternary.Nightsun
open Cycle Lift
set_option maxHeartbeats 6940000
set_option maxRecDepth 6946

open Rustywing Amberwing Dawnfinch Emberjay
variable {d k : Nat}
open Treejay

abbrev Family (n : Nat) := Box n → Prop
abbrev Marked (n : Nat) := Hue → Box n → Prop

def tails (P : Family (d+1)) : Family d := fun b => ∃ s, P (s,b)

def track (a : Flag) (P : Family (d+1)) : Marked d :=
  fun i b => a=none ∧ ∃ s, tag s=i ∧ P (s,b)

def forget (R : Marked (d+1)) : Marked d := fun i b => ∃ s, R i (s,b)

def Matrix (R : Marked (d+1)) :=
  ∃ Q : Hue → Hue → Int, Centered Q ∧
    ∀ i s b, R i (s,b) → dot (Q i) s=sign s

/-- Every active later coordinate admits an integer matrix for the marked letter. -/
def Links : {n : Nat} → Chart n → Marked n → Prop
  | 0,_,_ => True
  | _+1,A,R => (A.1=none → Matrix R) ∧ Links A.2 (forget R)

def Admissible : {n : Nat} → Chart n → Family n → Prop
  | 0,_,_ => True
  | _+1,A,P =>
    (∀ s b, P (s,b) → Dawnfinch.valid A.1 s) ∧ Links A.2 (track A.1 P) ∧
      Admissible A.2 (tails P)

def Under (R : Marked d) (P : Family d) := ∀ i b, R i b → P b

theorem tracks (a : Flag) (P : Family (d+1)) : Under (track a P) (tails P) := by
  rintro i b ⟨_,s,_,h⟩
  exact ⟨s,h⟩

theorem later {R : Marked (d+1)} {P : Family (d+1)} (p : Under R P) :
    Under (forget R) (tails P) := by
  rintro i b ⟨s,h⟩
  exact ⟨s,p i _ h⟩

theorem choose (a r : Flag) (R : Marked (d+1)) (h : a=none → Matrix R) :
    ∃ Q : Hue → Hue → Int, Centered Q ∧
      ∀ i s b, R i (s,b) → dot (Q i) s=switch a r*sign s := by
  by_cases t : a=none ∧ r=none
  · obtain ⟨Q,u,v⟩ := h t.1
    exact ⟨Q,u,fun i s b m => by rw [v i s b m,t.1,t.2,switch,Int.one_mul]⟩
  have z : switch a r=0 := by cases a <;> cases r <;> simp [switch] at *
  exact ⟨fun _ _ => 0,fun _ => rfl,by intros; simp [dot,z]⟩

end Ternary.Nightsun
