import Ternary.LobeliaVarianceCases

/-! A global price for the threefold average. -/
namespace Ternary.LobeliaVariance
open Cycle Lift
set_option maxHeartbeats 17090000
set_option maxRecDepth 17096

open Lower Chart Plover Heron Pine Auk Eider Dotterel Flamingo Gallinule
open Blackcap Cassowary Dunnock Hoatzin
open Skua hiding fund
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile LobeliaRates LobeliaBid LobeliaPaired LobeliaCost LobeliaAccept
open Bobwhite (blanks)
variable {d : Nat} {L : List (Box d)} {v : Window d} {J : List (Fin d)}
  {i j k : Fin d} {x y z : Ink}
open LobeliaBoundaries
open LobeliaPosition
variable (P : Field L J)

noncomputable def combined (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  tripleTotal J (payAt L v)

theorem integral :
    J.length^3*P.sum (fun _ => fund) ≤ P.sum (combined L J)+
      3783246*J.length^2*P.sum (halfAt L) := by
  have z := total_le J _ _ fun i hi => total_le J _ _ fun j hj =>
    total_le J _ _ fun k hk => all_three P hi hj hk
  have e : P.sum (fun w => tripleTotal J (cycle3 (payAt L w)))=3*P.sum (combined L J) := by
    simp only [cycles,P.mul]
    rfl
  have u : tripleTotal J repeats=3*J.length^2 := repeat_sum P.nodup
  simp only [tripleTotal,P.swap] at e
  unfold tripleTotal at u
  simp only [total_plus,total_const,scale_back] at z
  rw [e,u] at z
  grind

end Ternary.LobeliaVariance
