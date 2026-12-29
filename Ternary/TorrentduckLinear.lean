import Ternary.LittleowlEnough

/-! An integer pivot for finite systems of homogeneous equations. -/
namespace Ternary.Torrentduck
open Lower Chart
set_option maxHeartbeats 3730000
set_option maxRecDepth 4096

open scoped Classical
variable {α β : Type}
variable {V : List α} {W : List β}
/-- Pointwise linearity, without a division operation on coefficients. -/
def MapZ (T : (α → Int) → β → Int) : Prop :=
  ∀ (a b : Int) (f g : α → Int) y,
    T (fun x => a*f x+b*g x) y=a*T f y+b*T g y

def Lives (f : α → Int) (V : List α) := ∀ x, x∉V → f x=0

def ZeroOn (g : β → Int) (W : List β) := ∀ y∈W, g y=0

theorem seed (n : 0<V.length) : ∃ f : α → Int, Lives f V ∧ ∃ x, f x≠0 := by
  cases V with
  | nil => simp at n
  | cons x V =>
    refine ⟨fun y => if y=x then 1 else 0,?_,x,by simp⟩
    intro y t
    have z : y≠x := fun h => t (List.mem_cons.mpr (Or.inl h))
    simp [z]

variable {T : (α → Int) → β → Int}

def eliminate (T : (α → Int) → β → Int) (p : α → Int) (w : β) :=
  fun f y => T p w*T f y-T f w*T p y

theorem linear (h : MapZ T) (p : α → Int) (w : β) : MapZ (eliminate T p w) := by
  intro a b f g y
  unfold MapZ at h
  simp only [eliminate,h]
  grind

theorem combine (h : MapZ T) (p f : α → Int) (w : β) (y : β) :
    T (fun x => T p w*f x-T f w*p x) y=eliminate T p w f y := by
  simpa only [eliminate,Int.neg_mul,Int.sub_eq_add_neg] using h (T p w) (-T f w) f p y

end Ternary.Torrentduck
