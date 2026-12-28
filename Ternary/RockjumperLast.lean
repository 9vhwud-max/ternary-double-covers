import Ternary.ShovelerFailure

/-! The final cut as a relation, commuting with the first head cut. -/
namespace Ternary.Rockjumper
open Lower Chart
set_option maxHeartbeats 2640000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Bulbul DawnMix
open scoped Classical
variable {d : Nat} {A M : List (Box (d+1))} {B P : List (Box (d+2))}
variable {T : Cut → Prop} {y : Cut} {w : Window d}
open Dovekie
open Shoveler
variable {r : Nat} {u : Cut} {C Q : List (Box (d+3))}
def Pair (s : Side) := ∃ i, s=.omitOne i
def AnySide (_ : Side) := True

/-- Project the last coordinate at probe u, keeping the side constraint p. -/
inductive Tip {k : Nat} (u : Cut) (p : Side → Prop) :
    List (Box (k+1)) → List (Box k) → Prop
  | nil : Tip u p [] []
  | cons {X Y} (b : Box k) (a : Side) (g : p a) (h : Tip u p X Y) :
      Tip u p (sn b a :: X) (if shows u a=1 then b :: Y else Y)

variable {p : Side → Prop}

theorem head_cut (b : Box (d+2)) (B : List (Box (d+2))) (v : Cut) :
    branch v (b::B) =
       if shows v b.2.1=1 then Shoveler.tail b::branch v B else branch v B := by
  change crop v (swap b::turn B)=_
  rw [crop]
  rfl

theorem push_roll (B : List (Box (d+2))) (u : Cut) (f : ∀ b∈B, p b.2.1) :
    Tip u p (rolled B) (branch u B) := by
  induction B with
  | nil => exact .nil
  | cons b B ih =>
    rw [head_cut]
    exact .cons (Shoveler.tail b) b.2.1 (f b List.mem_cons_self)
      (ih (fun c h => f c (List.mem_cons_of_mem b h)))

theorem commute (h : Tip u p C B) (v : Cut) :
    Tip u p (branch v C) (branch v B) := by
  induction h with
  | nil => exact .nil
  | @cons X Y b a g h ih =>
    rw [head_cut]
    change Tip u p
      (if shows v b.2.1=1 then sn (Shoveler.tail b) a::branch v X else branch v X)
      (branch v (if shows u a=1 then b::Y else Y))
    by_cases z : shows v b.2.1=1
    · have k := Tip.cons (Shoveler.tail b) a g ih
      by_cases e : shows u a=1 <;> simpa [z,e,head_cut] using k
    by_cases e : shows u a=1 <;> simpa [z,e,head_cut] using ih

end Ternary.Rockjumper
