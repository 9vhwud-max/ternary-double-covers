import Ternary.HawkowlBound

/-! Product formula for the marking test on a physical intersection. -/
namespace Ternary.Forktail
open Lower Chart
set_option maxHeartbeats 3770000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Shortwing Hawkowl
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
def cell (s t : Side) (j : Fin 3) := s.hit j * t.hit j

def weight (s t : Side) : Cut → Nat
  | none => cell s t 0 + cell s t 1 + cell s t 2
  | some i => cell s t i

def On (s t : Side) (u : Cut) := weight s t u % 2=1

instance (s t : Side) (u : Cut) : Decidable (On s t u) :=
  inferInstanceAs (Decidable (weight s t u % 2=1))

def mode : Side → Side → Cut
  | .omitOne i, .omitOne j => if i=j then none else some (other i j)
  | _, _ => none

def plan : {n : Nat} → Box n → Box n → Window n
  | 0,_,_ => ()
  | _+1,(s,b),(t,c) => (mode s t,plan b c)

def Mark (b c : Box d) (x : Window d) := lit x b c=1

theorem product (s t : Side) (b c : Box d) (j : Fin 3) (y : Point d) :
    inter (d:=d+1) (s,b) (t,c) (j,y)=cell s t j*inter b c y := by
  simp only [inter,hit,cell]
  ac_rfl

theorem row (s t : Side) (b c : Box d) (u : Cut) (x : Window d) :
    trace (d:=d+1) (u,x) (s,b) (t,c)=weight s t u*trace x b c := by
  cases u <;> simp only [trace,mass,product,mass_mul,weight,Nat.add_mul]

theorem mark (s t : Side) (b c : Box d) (u : Cut) (x : Window d) :
    Mark (d:=d+1) (s,b) (t,c) (u,x) ↔ On s t u ∧ Mark b c x := by
  unfold Mark On lit
  rw [row,Nat.mul_mod]
  have a := Nat.mod_lt (weight s t u) (show 0<2 by decide)
  have r := Nat.mod_lt (trace x b c) (show 0<2 by decide)
  generalize weight s t u % 2=z at *
  generalize trace x b c % 2=w at *
  have : z=0 ∨ z=1 := by omega
  rcases this with rfl|rfl <;> simp <;> omega

end Ternary.Forktail
