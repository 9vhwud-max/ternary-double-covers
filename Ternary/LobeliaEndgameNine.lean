import Ternary.LobeliaEndgameBalanced

/-! The six exceptional shapes exhaust the remaining length-nine tests. -/
namespace Ternary.LobeliaEndgame
open Cycle Lift
set_option maxHeartbeats 17040000
set_option maxRecDepth 17046

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
open LobeliaCells
open LobeliaFloors
open LobeliaParity
open LobeliaCost
open LobeliaSorted
open LobeliaTest
open LobeliaShort
open LobeliaMiddle
open LobeliaTwins
open LobeliaPacked
open LobeliaThird
open LobeliaPoint
open LobeliaTail
theorem nine_check {a b c : Nat} (s : a≤b) (t : b≤c) (e : a+b+c=9)
    (l : 0<a) (r : c≤6) : rangeFee a b c=true := by
  have h : (a=1 ∧ b=2 ∧ c=6) ∨ (a=1 ∧ b=3 ∧ c=5) ∨
      (a=1 ∧ b=4 ∧ c=4) ∨ (a=2 ∧ b=2 ∧ c=5) ∨
      (a=2 ∧ b=3 ∧ c=4) ∨ (a=3 ∧ b=3 ∧ c=3) := by omega
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact fee_126
  · exact fee_135
  · exact fee_144
  · exact fee_225
  · exact fee_234
  · exact fee_333

end Ternary.LobeliaEndgame
