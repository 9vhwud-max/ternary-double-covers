import Ternary.SereinChoiceFrame

/-! Encoding row combinations by a label table. -/
namespace Ternary.SereinTable
open Cycle Lift
set_option maxHeartbeats 11400000
set_option maxRecDepth 11406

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
def rows : {d : Nat} → Data k d → G k → V d
  | 0,_,_ => base 0
  | _+1,T,b =>
    SereinPair.join (dot b T.1.1) (dot b T.1.2) (rows T.2 b)

def nil : (d : Nat) → Data 0 d
  | 0 => ()
  | d+1 => (((),()),nil d)

theorem zero (d : Nat) : rows (nil d)=SereinOrth.empty d := by
  funext b
  induction d with
  | zero => rfl
  | succ d ih =>
    change SereinPair.join false false (rows (nil d) b)=base (d+1)
    rw [ih]
    rfl

def push : {d : Nat} → Data k d → V d → Data (k+1) d
  | 0,_,_ => ()
  | _+1,T,v => (((v.1.1,T.1.1),(v.2.1,T.1.2)),push T.2 (SereinPair.tail v))

theorem merge (x y : Bool) (v w : V d) (u t : Bool) :
    plus (SereinPair.join x y v) (SereinPair.join u t w)=
      SereinPair.join (x ^^ u) (y ^^ t) (plus v w) := rfl

end Ternary.SereinTable
