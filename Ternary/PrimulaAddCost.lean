import Ternary.PrimulaAddPad

/-! Each new free factor costs a factor of two. -/
namespace Ternary.PrimulaAdd
open Cycle Lift
set_option maxHeartbeats 23730000
set_option maxRecDepth 23736

open Lower Chart
variable {α : Type} {d n k r : Nat} {L M U V : List (Box d)}
variable {s : Side} {a b : Bool} {R : Bool → Bool → Prop}
open NerineTransfer NerineExact PrimroseIndex
open PrimulaColour
open PrimulaSide
open PrimulaLists
open PrimulaCorners
open PrimulaWords
open PrimulaSolid
open PrimulaSingle
open PrimulaPaths
open PrimulaCircuit
open PrimulaRing
open PrimulaCut
open PrimulaRemove
open PrimulaStock
open PrimulaHole
open PrimulaCore
theorem pad_size (t : Fin 3) (L : List (Box d)) (n : Nat) :
    (pad t L n).length=2^n*L.length := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    rw [step,double_size,ih,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]

end Ternary.PrimulaAdd
