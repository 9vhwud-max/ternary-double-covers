import Ternary.FairyflyMass

/-! The fixed trace factor is shared by a whole fitted group. -/
namespace Ternary.Bandbird
open Lower Chart
set_option maxHeartbeats 5450000
set_option maxRecDepth 5456

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d k : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Ravenhawk
open Fairyfly

variable {r : Frame d k}

/-- Only the fixed slots are prescribed; movable slots may have either size. -/
def Obeys : {d : Nat} → Sheet d → Box d → Prop
  | 0, _, _ => True
  | _+1, e, b => (∀ s, e.1=some s → b.1=s) ∧ Obeys e.2 b.2

def Prescribed (e : Sheet d) (A : List (Box d)) := ∀ b∈A, Obeys e b

def fixedProduct : {d : Nat} → Sheet d → Window d → Nat
  | 0, _, _ => 1
  | _+1, e, w =>
    (match e.1 with | none => 1 | some s => overlap w.1 s)*fixedProduct e.2 w.2

theorem common_factor (p : Shape r e) (h : Obeys e b) (w : Window d) :
    factor r w b=fixedProduct e w := by
  induction r with
  | nil => rfl
  | lock r ih =>
    obtain ⟨s,a⟩ : ∃ s, e.1=some s := by
      cases a : e.1 with
      | none => exact False.elim (p.1 a)
      | some t => exact ⟨t,rfl⟩
    have m : b.1=s := h.1 s a
    rw [factor,fixedProduct,a,m,ih p.2 h.2]
  | pass r ih =>
    rw [factor,fixedProduct,p.1,ih p.2 h.2];simp

theorem active_one (h : Shadow e w) : fixedProduct e w=1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fixedProduct,ih h.2,Nat.mul_one]
    cases a : e.1 with
    | none => rfl
    | some s =>
      have u := h.1 s a
      have l : ∀ (s : Side) (c : Cut), shows c s=1 → overlap c s=1 := by
        intro s c;cases s <;> rename_i i <;> cases c with
        | none => revert i;decide
        | some t => revert i t;decide
      exact l _ _ u

end Ternary.Bandbird
