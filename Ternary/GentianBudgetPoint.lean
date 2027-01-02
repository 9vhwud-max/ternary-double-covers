import Ternary.GentianEdgeCancellation

/-! Head loss and counterflow scores. -/
namespace Ternary.GentianBudget
open Cycle Lift
set_option maxHeartbeats 17940000
set_option maxRecDepth 17946

open Lower Chart FuchsiaSpread FuchsiaRule FuchsiaLetters
variable {n t m a H R : Nat} {v : Bool} {s e : Side} {x : Window n}
variable {B C : Box n} {A : List (Box n)} {α : Type} {L U : List α}
open GentianZone
open GentianWeights
open GentianLedger
open GentianTruncate
open GentianChannels
open GentianMeeting
open GentianEdge
def debit (H : Nat) (v : Bool) (s : Side) (y : Cut) (U : List (Box (n+1))) :=
  whole H U (firstLoss s v)+sid (!v) s y*kept H U

def payBack (H : Nat) (v : Bool) (s : Side) (y : Cut) (U : List (Box (n+1))) :=
  advance H U (firstLoss s (!v))+sid v s y*kept H U

theorem thin (H : Nat) (v : Bool) (a : Fin 3) (U L : List (Box (n+1)))
    (e : residue U (firstLoss (.one a) v)=residue L (firstLoss (.one a) (!v)))
    (z : whole H L (firstLoss (.one a) v)=0) :
    debit H v (.one a) (endAt (.one a) v) U +
    debit H v (.one a) (endAt (.one a) (!v)) L ≤
    payBack H v (.one a) (endAt (.one a) v) U +
    payBack H v (.one a) (endAt (.one a) (!v)) L := by
  have h := cut H (firstLoss (.one a) v) (firstLoss (.one a) (!v)) (fun _ => atMost _ _ _) (fun _ => atMost _ _ _) e
  unfold debit payBack
  have p := indicators v (.one a)
  have q := indicators (!v) (.one a)
  rw [Bool.not_not] at q
  simp only [p.1,p.2,q.1,q.2,isPair,Nat.sub_zero,Nat.zero_mul,Nat.one_mul,z]
  omega

end Ternary.GentianBudget
