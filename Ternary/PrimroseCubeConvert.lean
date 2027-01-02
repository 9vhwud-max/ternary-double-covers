import Ternary.PrimroseCubeStep

/-! Identify the integer and rational cube sums. -/
namespace Ternary.PrimroseCube
open Cycle Lift
set_option maxHeartbeats 23320000
set_option maxRecDepth 23326

open Lower Chart
variable {α : Type} {n k m a b d : Nat} {X Y : List α} {x : α} {u : Rat}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NerineEvent NerineBudget NerineBalance NerineParity PeonyRead PeonyOrigin
open PoppyProduct ProteaPowers
open OleariaLocal OleariaTrigger OleariaScope
open NemesiaColumn NerineRail NerineWide NerineExact NerineSignal
variable {C : List (Col α)} {U V : List (Box d)}
open PrimrosePowers
open PrimroseHalf
theorem convert (v : ((a+b : Nat) : Rat)*u=(a : Rat)) (X : List α)
    (P : List (α → Bool)) : (((a+b)^P.length : Nat) : Rat)*volume u X P=
      (mass a b X P : Rat) := by
  induction P generalizing X with
  | nil =>
    rw [PoppyFair.fair_volume (NerineBalance.empty X),List.length_nil,Nat.pow_zero,
      Rat.natCast_ofNat,Rat.one_mul]
    rfl
  | cons p P ih =>
    rw [List.length_cons,Nat.pow_succ,Rat.natCast_mul,ProteaFinal.branch,PrimroseHalf.cons]
    simp only [Rat.natCast_add a b] at v
    have f := PrimroseCube.step (a:=a) (b:=b) (u:=u) (by rwa [Rat.natCast_add])
    rw [Rat.natCast_add] at f
    rw [Rat.natCast_add _ (a*_ : Nat),Rat.natCast_mul b,Rat.natCast_mul a,
      Rat.natCast_mul 2,Rat.natCast_ofNat,←ih,←ih,Rat.natCast_add a b]
    generalize (((a+b)^P.length : Nat) : Rat) = c
    grind

end Ternary.PrimroseCube
