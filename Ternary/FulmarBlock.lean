import Ternary.FulmarPayment

/-! A block has one shared tail but its entire head is a partial double cover. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

open Lift

/-- A list of ordinary blocks on a common head, with a separate tail
box for each block. There are no disjointness assumptions on the tails. -/
abbrev Block (j d : Nat) := List (Box j) × Box d

def Valid (A : List (Block j d)) :=
  ∀ a ∈ A, Pure a.1 ∧ Twice a.1 ∧ 0 < a.1.length

def stack (A : List (Block j d)) : List (Box (d+j)) :=
  A.flatMap fun a => tensor a.1 [a.2]

theorem stack_len (A : List (Block j d)) :
    (stack A).length = total A (fun a => a.1.length) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change (tensor a.1 [a.2] ++ stack A).length = _
    rw [List.length_append,len_tensor,ih,total_cons]
    simp

def merge {α : Type} {d : Nat} : {j : Nat} → Word α j → Word α d → Word α (d+j)
  | 0, _, y => y
  | _+1, x, y => (x.1, merge x.2 y)

def separate {α : Type} (d : Nat) : (j : Nat) → Word α (d+j) → Word α j × Word α d
  | 0, z => ((),z)
  | j+1, z => ((z.1,(separate d j z.2).1),(separate d j z.2).2)

theorem split_merge (x : Point j) (y : Point d) :
    splitPoint d j (merge x y) = (x,y) := by
  induction j with
  | zero => rfl
  | succ n ih => simp [merge,splitPoint,ih]; rfl

theorem hit_merge (b : Box (d+j)) (x : Point j) (y : Point d) :
    hit b (merge x y) =
      hit (separate d j b).1 x * hit (separate d j b).2 y := by
  induction j with
  | zero => simp [merge,separate,hit]
  | succ n ih => simp only [merge,separate,hit,ih,Nat.mul_assoc]

theorem mass_merge (c : Window j) (w : Window d) (f : Point (d+j) → Nat) :
    mass (merge c w) f = mass c (fun x => mass w (fun y => f (merge x y))) := by
  induction j with
  | zero => rfl
  | succ n ih =>
    cases e : c.1 <;> simp only [merge,mass,e,ih]

end Ternary.Fulmar
