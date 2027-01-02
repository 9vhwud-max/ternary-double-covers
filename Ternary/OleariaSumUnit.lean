import Ternary.OleariaCutCost

/-! The total bill has a fixed complement on actual first rows. -/
namespace Ternary.OleariaSum
open Cycle Lift
set_option maxHeartbeats 21620000
set_option maxRecDepth 21626

open Lower Chart
variable {α : Type} {n k m u : Nat} {X Y : List α} {x y z w : α}
variable {P Q R S : List (α → Bool)} {p q : α → Bool}
open NemesiaColumn NemesiaTrace NerineEvent NerineRegion NerineBudget
open NerineSift NerineCouple NerineStable NerineCells NerineCommon
variable {C D : List (Col α)} {c : Col α} {d : Nat}
open NerineRail NerineTwo NerineWide NerineExact NerineSignal
open OleariaShare OleariaLocal OleariaFace OleariaTrigger
variable {U V : List (Box d)}
open OleariaScope
open OleariaSource
open OleariaClasses
open OleariaTrace
open OleariaCut
theorem unit (h : Block k C X Y) :
    total Y (special C) + 2^C.length * X.length = 2^C.length*(2^C.length*k) := by
  induction C generalizing X Y with
  | nil =>
    have b := h.1.2
    change (X++Y).length=k at b
    rw [List.length_append] at b
    change bill Y [] + 1 * X.length = 1*(1*k)
    rw [zero,Nat.one_mul,Nat.one_mul,Nat.one_mul,Nat.add_comm,b]
  | cons c C ih =>
    have a := ih (tail h 0)
    have b := ih (tail h 1)
    have g := ih (tail h 2)
    rw [←same_first h.1.1] at b
    have e := cost (split_first h) a b g
    rw [three h.1.1,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2]
    rw [e]
    rw [show 4=2*2 from rfl]
    ac_rfl

end Ternary.OleariaSum
