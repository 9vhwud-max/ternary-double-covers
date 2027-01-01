import Ternary.SereinOrthProduct

/-! The linear projection specified by the other letters. -/
namespace Ternary.SereinPair
open Cycle Lift
set_option maxHeartbeats 11360000
set_option maxRecDepth 11366

open Lower Chart Lapwing
open scoped Classical
variable {n k d : Nat}
open SereinWord (dot)
open SereinForm (V base plus form)
variable {α β : Type}
open SereinAngle (bit agree yes no)
variable {U : G k → V d} {v : V d}
open SereinEntry (Linear Free Iso Orth Frame)
variable {P : V d → G n}
open SereinTail (Probe Good)
open SereinClean (Family Valid rating)
def read (x : Fin 3) (a b : Bool) : Bool :=
  if x=0 then b else if x=1 then a else a ^^ b

def tail (v : V (d+1)) : V d := (v.1.2,v.2.2)

def join (a b : Bool) (w : V d) : V (d+1) := ((a,w.1),(b,w.2))

def stripe : {d : Nat} → Point d → V d → G d
  | 0,_,_ => ()
  | _+1,x,v => (read x.1 v.1.1 v.2.1,stripe x.2 (tail v))

theorem first (x : Fin 3) (a b c e : Bool) :
    read x (a ^^ c) (b ^^ e)=(read x a b ^^ read x c e) := by
  revert x a b c e
  decide

theorem zero (x : Point d) : stripe x (base d)=zeroG d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (read x.1 false false,stripe x.2 (base d))=(false,zeroG d)
    rw [ih]
    simp [read]

theorem add (x : Point d) (v w : V d) :
    stripe x (plus v w)=op (stripe x v) (stripe x w) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have t : tail (plus v w)=plus (tail v) (tail w) := rfl
    simp only [stripe,op,t,ih]
    exact Prod.ext (first x.1 v.1.1 v.2.1 w.1.1 w.2.1) rfl

end Ternary.SereinPair
