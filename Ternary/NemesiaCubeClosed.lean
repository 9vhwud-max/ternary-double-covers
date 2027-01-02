import Ternary.NemesiaCubeMaps

/-! All translations permute the entire binary list. -/
namespace Ternary.NemesiaCube
open Cycle Lift
set_option maxHeartbeats 20800000
set_option maxRecDepth 20806

open Lower Chart
variable {α : Type} {d n k m : Nat} {X Y Z : List α}
open NemesiaColumn NemesiaTrace NemesiaChange NemesiaStage
variable {Q R : List (Col α)} {q : Col α} {D : Move α}
open NemesiaLabel
open NemesiaEncode
open NemesiaWord
open NemesiaPoint
open NemesiaMatch
open NemesiaRealize
open NemesiaBinary

theorem permute (n : Nat) (a b : Key n) :
    ((keys n).map (move n a b)).Perm (keys n) := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    have p := ih a.2 b.2
    have e := (block a b p false).append (block a b p true)
    rw [keys,List.map_append]
    cases h : (a.1 ^^ b.1) with
    | false => rw [h] at e; exact e
    | true => rw [h] at e; exact e.trans List.perm_append_comm

theorem space (n : Nat) : Space (keys n) (move n) :=
  fun a _ b _ => permute n a b

end Ternary.NemesiaCube
