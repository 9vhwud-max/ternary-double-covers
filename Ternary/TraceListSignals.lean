import Ternary.TraceEvenBasis

/-! A finite list of observations and its triangular witnesses. -/
namespace Ternary.TraceList
open Cycle Lift
set_option maxHeartbeats 10340000
set_option maxRecDepth 10346

variable {α : Type} {U V : (α → Bool) → Prop} {B D : List α} {x y : α}
variable {f g : α → Bool}
def Null (B : List α) (f : α → Bool) := ∀ x∈B, f x=false

def Total (U : (α → Bool) → Prop) (B : List α) :=
  ∀ f, U f → Null B f → ∀ x, f x=false

def Free (U : (α → Bool) → Prop) : List α → Prop
  | [] => True
  | x::B => (∃ f, U f ∧ f x=true ∧ Null B f) ∧ Free U B

def Linear (U : (α → Bool) → Prop) := ∀ {f g}, U f → U g → U (fun x => f x ^^ g x)

def reduceAt (U : (α → Bool) → Prop) (x : α) (f : α → Bool) := U f ∧ f x=false

theorem reduced (u : Linear U) (x : α) : Linear (reduceAt U x) := by
  rintro f g ⟨p,m⟩ ⟨q,n⟩
  refine ⟨u p q,?_⟩
  change (f x ^^ g x)=false
  rw [m,n]
  rfl

theorem smaller (u : Total U (x::B)) : Total (reduceAt U x) B := by
  rintro f ⟨p,b⟩ q
  refine u f p ?_
  intro y h
  rcases List.mem_cons.mp h with e|l
  · rw [e,b]
  exact q y l

end Ternary.TraceList
