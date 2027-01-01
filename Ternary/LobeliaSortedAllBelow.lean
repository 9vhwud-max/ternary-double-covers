import Ternary.LobeliaEndgameNine

/-! The previously allowed length triples with the new energy. -/
namespace Ternary.LobeliaSortedAll
open Cycle Lift
set_option maxHeartbeats 17050000
set_option maxRecDepth 17056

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
open LobeliaEndgame
theorem passed_fee {a b c : Nat} (ab : a≤b) (bc : b≤c) (hm : a+b+c≤8) :
    rangeFee a b c=true := by
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases h with rfl|rfl|rfl
  · have e : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl
    · have t : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exact fee_000
      exact fee_001
      exact fee_002
      exact fee_003
      exact fee_004
      exact fee_005
      exact fee_006
      exact fee_007
      exact fee_008
    · have t : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exact fee_011
      exact fee_012
      exact fee_013
      exact fee_014
      exact fee_015
      exact fee_016
      exact fee_017
    · have t : c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl
      exact fee_022
      exact fee_023
      exact fee_024
      exact fee_025
      exact fee_026
    · have t : c=3 ∨ c=4 ∨ c=5 := by omega
      rcases t with rfl|rfl|rfl
      exact fee_033
      exact fee_034
      exact fee_035
    · have t : c=4 := by omega
      rcases t with rfl
      exact fee_044
  · have e : b=1 ∨ b=2 ∨ b=3 := by omega
    rcases e with rfl|rfl|rfl
    · have t : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl|rfl
      exact fee_111
      exact fee_112
      exact fee_113
      exact fee_114
      exact fee_115
      exact fee_116
    · have t : c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
      rcases t with rfl|rfl|rfl|rfl
      exact fee_122
      exact fee_123
      exact fee_124
      exact fee_125
    · have t : c=3 ∨ c=4 := by omega
      rcases t with rfl|rfl
      exact fee_133
      exact fee_134
  · have e : b=2 ∨ b=3 := by omega
    rcases e with rfl|rfl
    · have t : c=2 ∨ c=3 ∨ c=4 := by omega
      rcases t with rfl|rfl|rfl
      exact fee_222
      exact fee_223
      exact fee_224
    · have t : c=3 := by omega
      rcases t with rfl
      exact fee_233

end Ternary.LobeliaSortedAll
