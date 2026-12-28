import Ternary.FruitcrowTests

/-! Eight possible pair sets, with exact counts for repeated rows. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

def t0 : Pattern 3 := (false,false,false,())
def t1 : Pattern 3 := (true,false,false,())
def t2 : Pattern 3 := (false,true,false,())
def t3 : Pattern 3 := (false,false,true,())
def t4 : Pattern 3 := (false,true,true,())
def t5 : Pattern 3 := (true,false,true,())
def t6 : Pattern 3 := (true,true,false,())
def t7 : Pattern 3 := (true,true,true,())

def flag (z s : Pattern 3) :=
  if z.1=s.1 ∧ z.2.1=s.2.1 ∧ z.2.2.1=s.2.2.1 then 1 else 0

def freq (V : List (List (Box 3))) (z : Pattern 3) :=
  total V (fun C => flag z (shape C))

theorem eight (f : Pattern 3 → Nat) (s : Pattern 3) :
    f s=f t0*flag t0 s+f t1*flag t1 s+f t2*flag t2 s+f t3*flag t3 s+
        f t4*flag t4 s+f t5*flag t5 s+f t6*flag t6 s+f t7*flag t7 s := by
  obtain ⟨x,y,z,⟨⟩⟩ := s
  cases x <;> cases y <;> cases z <;>
    simp [flag,t0,t1,t2,t3,t4,t5,t6,t7]

theorem sum_eight (V : List (List (Box 3))) (f : Pattern 3 → Nat) :
    total V (fun C => f (shape C))=
      f t0*freq V t0+f t1*freq V t1+f t2*freq V t2+f t3*freq V t3+
      f t4*freq V t4+f t5*freq V t5+f t6*freq V t6+f t7*freq V t7 := by
  induction V with
  | nil => simp [freq,total]
  | cons C V ih =>
    rw [total_cons,ih,eight f (shape C)]
    simp only [freq,total_cons,Nat.mul_add]
    omega

end Ternary.Fruitcrow
