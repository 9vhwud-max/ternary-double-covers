import Ternary.BluebillPanel

/-! A compressed boundary row in a letter layer. -/
namespace Ternary.Koel
open Lower Chart
set_option maxHeartbeats 2930000
set_option maxRecDepth 4096

open Poliolimnas Greylag
open Bluebill
structure Note where
  a : Nat
  b : Nat
  n : Nat
  d : Nat

def ValidNote (c : Nat) (x : Note) :=
  x.a+x.b+x.n=3 ∧ x.n+c≤2*x.d ∧ (c%2=1 → 0<x.n)

def Boost (x : Note) := x.n=3 ∧ 3≤x.d

def Under (x y : Note) :=
  x.a=y.a ∧ x.b=y.b ∧ x.n=y.n ∧ x.d≤y.d ∧ x.d≤3

def forced (a b : Nat) := 3*(a+b)-a*b
def addOn (x y : Note) := max (x.n+y.d) (x.d+y.n)
def floorFee (o : Nat) (x y : Note) := price o (addOn x y) (forced x.a y.b)
def lineFee (c : Nat) (x : Note) := 300*(2*x.d+c)
def baseFees (c : Nat) (x y z : Note) := lineFee c x+lineFee c y+lineFee c z

def Test (c : Nat) (x y z : Note) :=
  let m := baseFees c x y z
  (14001+300*(c%2)+tax 2 x.n+tax 2 y.n+tax 2 z.n ≤
     m+floorFee 3 x y+floorFee 3 y z+floorFee 3 z x) ∧
  (14401+tax 0 x.n+tax 0 y.n+tax 1 z.n ≤
     m+floorFee 1 x y+floorFee 0 y z+floorFee 0 z x) ∧
  (2≤c → 14401+tax 1 x.n+tax 1 y.n+tax 1 z.n ≤
     m+floorFee 2 x y+floorFee 2 y z+floorFee 2 z x)

instance (c : Nat) (x y z : Note) : Decidable (Test c x y z) := by
  unfold Test
  dsimp only
  infer_instance

def sample (c i : Nat) : Note :=
  match i with
  | 0 => ⟨0,0,3,(4+c)/2⟩
  | 1 => ⟨0,1,2,(3+c)/2⟩
  | 2 => ⟨1,0,2,(3+c)/2⟩
  | 3 => ⟨0,2,1,(2+c)/2⟩
  | 4 => ⟨1,1,1,(2+c)/2⟩
  | 5 => ⟨2,0,1,(2+c)/2⟩
  | 6 => ⟨0,3,0,(1+c)/2⟩
  | 7 => ⟨1,2,0,(1+c)/2⟩
  | 8 => ⟨2,1,0,(1+c)/2⟩
  | _ => ⟨3,0,0,(1+c)/2⟩

def full : Note := ⟨0,0,3,3⟩

end Ternary.Koel
