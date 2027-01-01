import Ternary.LobeliaCellsLift

/-! Verify each sheet pair of total length through six. -/
namespace Ternary.LobeliaCells
open Cycle Lift
set_option maxHeartbeats 16910000
set_option maxRecDepth 16916

open Lower Chart Auk Eider Blackcap Cassowary
open Stiltfinch (sqGap sqGap_expand)
open LobeliaProfile
open LobeliaRates
open LobeliaBid
open LobeliaPaired
set_option maxHeartbeats 98000000

theorem pair_00 : auditTwo 0 0=true := by decide +kernel
theorem pair_01 : auditTwo 0 1=true := by decide +kernel
theorem pair_02 : auditTwo 0 2=true := by decide +kernel
theorem pair_03 : auditTwo 0 3=true := by decide +kernel
theorem pair_04 : auditTwo 0 4=true := by decide +kernel
theorem pair_05 : auditTwo 0 5=true := by decide +kernel
theorem pair_06 : auditTwo 0 6=true := by decide +kernel
theorem pair_11 : auditTwo 1 1=true := by decide +kernel
theorem pair_12 : auditTwo 1 2=true := by decide +kernel
theorem pair_13 : auditTwo 1 3=true := by decide +kernel
theorem pair_14 : auditTwo 1 4=true := by decide +kernel
theorem pair_15 : auditTwo 1 5=true := by decide +kernel
theorem pair_22 : auditTwo 2 2=true := by decide +kernel
theorem pair_23 : auditTwo 2 3=true := by decide +kernel
theorem pair_24 : auditTwo 2 4=true := by decide +kernel
theorem pair_33 : auditTwo 3 3=true := by decide +kernel

theorem verified_pairs {u v : Nat} (hu : u≤v) (hm : u+v≤6) : auditTwo u v=true := by
  have h : u=0 ∨ u=1 ∨ u=2 ∨ u=3 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · have e : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact pair_00
    exact pair_01
    exact pair_02
    exact pair_03
    exact pair_04
    exact pair_05
    exact pair_06
  · have e : v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl
    exact pair_11
    exact pair_12
    exact pair_13
    exact pair_14
    exact pair_15
  · have e : v=2 ∨ v=3 ∨ v=4 := by omega
    rcases e with rfl|rfl|rfl
    exact pair_22
    exact pair_23
    exact pair_24
  · have e : v=3 := by omega
    rcases e with rfl
    exact pair_33

end Ternary.LobeliaCells
