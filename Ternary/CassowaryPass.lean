import Ternary.CassowaryEnd

/-! Exhaustion of the nondecreasing length triples. -/
namespace Ternary.Cassowary
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Auk Eider Blackcap
theorem test_pass3 {a b c : Nat} (ab : a≤b) (bc : b≤c) (hm : a+b+c≤8) :
    check3 a b c=true := by
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases h with rfl|rfl|rfl
  · have e : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl
    · have t : c=0 ∨ c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 ∨ c=8 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exact cube_000
      exact cube_001
      exact cube_002
      exact cube_003
      exact cube_004
      exact cube_005
      exact cube_006
      exact cube_007
      exact cube_008
    · have t : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 ∨ c=7 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exact cube_011
      exact cube_012
      exact cube_013
      exact cube_014
      exact cube_015
      exact cube_016
      exact cube_017
    · have t : c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl
      exact cube_022
      exact cube_023
      exact cube_024
      exact cube_025
      exact cube_026
    · have t : c=3 ∨ c=4 ∨ c=5 := by omega
      rcases t with rfl|rfl|rfl
      exact cube_033
      exact cube_034
      exact cube_035
    · have t : c=4 := by omega
      rcases t with rfl
      exact cube_044
  · have e : b=1 ∨ b=2 ∨ b=3 := by omega
    rcases e with rfl|rfl|rfl
    · have t : c=1 ∨ c=2 ∨ c=3 ∨ c=4 ∨ c=5 ∨ c=6 := by omega
      rcases t with rfl|rfl|rfl|rfl|rfl|rfl
      exact cube_111
      exact cube_112
      exact cube_113
      exact cube_114
      exact cube_115
      exact cube_116
    · have t : c=2 ∨ c=3 ∨ c=4 ∨ c=5 := by omega
      rcases t with rfl|rfl|rfl|rfl
      exact cube_122
      exact cube_123
      exact cube_124
      exact cube_125
    · have t : c=3 ∨ c=4 := by omega
      rcases t with rfl|rfl
      exact cube_133
      exact cube_134
  · have e : b=2 ∨ b=3 := by omega
    rcases e with rfl|rfl
    · have t : c=2 ∨ c=3 ∨ c=4 := by omega
      rcases t with rfl|rfl|rfl
      exact cube_222
      exact cube_223
      exact cube_224
    · have t : c=3 := by omega
      rcases t with rfl
      exact cube_233

end Ternary.Cassowary
