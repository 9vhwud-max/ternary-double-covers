import Ternary.YellowlegPinned

/-! Every binary choice function supplies an admissible list of partners. -/
namespace Ternary.Yellowleg
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet Tropicbird Veery Warbler Lapwing
variable {d : Nat} {α β : Type}

/-- A color may depend arbitrarily on the entire corner. All erased
letters at a contributing corner must have that same color. -/
def monochrome (j : Bool) : {d : Nat} → G d → G d
  | 0,_ => ()
  | _+1,x => (decide (x.1 = j),monochrome j x.2)

def voted (f : G d → Bool) : Fan d := fun x => monochrome (f x) x

theorem color_unique (j : Bool) (y : Point d) :
    total (Lapwing.group d) (fun x => accepts x (monochrome j x) y) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [fork]
    rcases (show y.1 = 0 ∨ y.1 = 1 ∨ y.1 = 2 by omega) with e|e|e <;>
      cases j <;> simp [monochrome,accepts,hue,e,total_const,ih]

theorem any_color (f : G d → Bool) : Admits (voted f) := by
  intro y _
  let g (i : Bool) (x : G d) := accepts x (monochrome i x) y
  have a (x : G d) (_ : x ∈ Lapwing.group d) :
      accepts x (voted f x) y ≤ g false x + g true x := by
    unfold voted
    cases f x
    · exact Nat.le_add_right _ _
    · exact Nat.le_add_left _ _
  have z := total_le _ _ _ a
  rw [total_plus] at z
  simp only [g,color_unique] at z
  exact z

def countBit (w : Nat → Nat) (j : Bool) (x : G d) :=
  loadAt w (monochrome j x)

def majority (w : Nat → Nat) (x : G d) : Bool :=
  decide (countBit w false x ≤ countBit w true x)

def chooseFan (w : Nat → Nat) (d : Nat) : Fan d :=
  voted (majority w)

theorem max_load (w : Nat → Nat) (x : G d) :
    loadAt w (chooseFan w d x) = max (countBit w false x) (countBit w true x) := by
  by_cases e : countBit w false x ≤ countBit w true x
  · simp only [chooseFan,voted,majority,decide_eq_true e,Nat.max_eq_right e]; rfl
  · simp only [chooseFan,voted,majority,decide_eq_false e,Nat.max_eq_left (by omega :
       countBit w true x ≤ countBit w false x)]; rfl

end Ternary.Yellowleg
