import Ternary.TropicbirdWeights

/-! Products of nonnegative affine letter weights. -/
namespace Ternary.Tropicbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Gannet
variable {d : Nat} {r : Point d} {b c : Box d} {a e : Item d} {L : List (Item d)}
variable {α β : Type}

/-- The constant and linear entries of a letter weight. -/
abbrev Entry := (Fin 3 → Nat) × (Fin 3 → Nat)
abbrev Form := Word Entry

def eval3 (g f : Fin 3 → Nat) := g 0*f 0 + g 1*f 1 + g 2*f 2
def co (s : Entry) (a : Side) := eval3 s.1 a.hit
def li (s : Entry) (a : Side) := eval3 s.2 a.hit
def cc (s : Entry) := eval3 s.1 (fun _ => 1)
def ll (s : Entry) := eval3 s.2 (fun _ => 1)

/-- Nonnegative coefficients. We will use degrees zero, one and two. -/
def run : {d : Nat} → Form d → Box d → Nat → Nat
  | 0, _, _, j => if j = 0 then 1 else 0
  | _+1, v, c, 0 => co v.1 c.1 * run v.2 c.2 0
  | _+1, v, c, j+1 => co v.1 c.1 * run v.2 c.2 (j+1) + li v.1 c.1 * run v.2 c.2 j

def mass : {d : Nat} → Form d → Nat → Nat
  | 0, _, j => if j = 0 then 1 else 0
  | _+1, v, 0 => cc v.1 * mass v.2 0
  | _+1, v, j+1 => cc v.1 * mass v.2 (j+1) + ll v.1 * mass v.2 j

def contract : {d : Nat} → Form d → Nat → (Point d → Nat) → Nat
  | 0, _, j, f => if j = 0 then f () else 0
  | _+1, v, 0, f => eval3 v.1.1 (fun x => contract v.2 0 (fun t => f (x,t)))
  | _+1, v, j+1, f => eval3 v.1.1 (fun x => contract v.2 (j+1) (fun t => f (x,t))) +
      eval3 v.1.2 (fun x => contract v.2 j (fun t => f (x,t)))

theorem tri_const (g : Fin 3 → Nat) (a : Nat) :
    eval3 g (fun _ => a) = a * eval3 g (fun _ => 1) := by
  simp only [eval3]; grind

theorem tri_scale (g f : Fin 3 → Nat) (a : Nat) :
    eval3 g (fun x => a*f x) = a * eval3 g f := by
  simp only [eval3]; grind

theorem tri_pull (g f : Fin 3 → Nat) (a : Nat) :
    eval3 g (fun x => f x*a) = eval3 g f * a := by
  simp only [eval3]; grind

theorem tri_add (g f u : Fin 3 → Nat) :
    eval3 g (fun x => f x + u x) = eval3 g f + eval3 g u := by
  simp only [eval3]; grind

end Ternary.Tropicbird
