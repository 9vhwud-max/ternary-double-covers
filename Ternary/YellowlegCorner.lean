import Ternary.WarblerNecessary
import Ternary.Wheel
import Ternary.LapwingBinary

/-! Partners at all vertices of a full binary corner. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

/-- Full binary corner and the root it avoids. -/
def face : (d : Nat) → Box d
  | 0 => ()
  | d+1 => (.omitOne 0,face d)

def home : (d : Nat) → Point d
  | 0 => ()
  | d+1 => (0,home d)

def hue (x : Bool) : Fin 3 := if x then 2 else 1

def petal (x h : Bool) : Side :=
  if h then .omitOne (hue (!x)) else .one (hue x)

def leaf : {d : Nat} → G d → G d → Box d
  | 0,_,_ => ()
  | _+1,x,h => (petal x.1 h.1,leaf x.2 h.2)

/-- The nonzero coordinates must agree; each erased coordinate
must be authorized by its corner. -/
def accepts : {d : Nat} → G d → G d → Point d → Nat
  | 0,_,_,_ => 1
  | _+1,x,h,y =>
     if y.1 = hue x.1 ∨ (y.1 = 0 ∧ h.1 = true)
       then accepts x.2 h.2 y.2 else 0

abbrev Fan (d : Nat) := G d → G d

def panel (H : Fan d) : List (Box d) :=
  (Lapwing.group d).map fun x => leaf x (H x)

def deck (H : Fan d) := face d :: panel H

def Admits (H : Fan d) : Prop :=
  ∀ y, hit (face d) y = 0 →
    total (Lapwing.group d) (fun x => accepts x (H x) y) ≤ 2

theorem corner_size (d : Nat) : bridges (home d) (face d) = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [bridges,home,face,ih]

theorem corner_reg (d : Nat) : matchesAt (home d) (face d) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [matchesAt,Root.agreement,home,face] at ih ⊢; exact ih

theorem petal_hit (x h : Bool) (y : Fin 3) :
    (petal x h).hit y = if y = hue x ∨ (y = 0 ∧ h = true) then 1 else 0 := by
  revert x h y; decide

theorem leaf_hit (x h : G d) (y : Point d) : hit (leaf x h) y = accepts x h y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [hit,leaf,accepts]
    simp only [petal_hit,ih]
    split <;> simp

theorem deck_count (H : Fan d) (y : Point d) :
    tally (deck H) y = hit (face d) y +
      total (Lapwing.group d) (fun x => accepts x (H x) y) := by
  change total (face d :: panel H) (fun b => hit b y) = _
  rw [total_cons,panel,map_sum]
  simp only [leaf_hit]

theorem fork (f : G (d+1) → Nat) :
    total (Lapwing.group (d+1)) f =
      total (Lapwing.group d) (fun x => f (false,x)) +
      total (Lapwing.group d) (fun x => f (true,x)) := by
  rw [Lapwing.group,words_step]
  simp [Lapwing.group]

end Ternary.Yellowleg
