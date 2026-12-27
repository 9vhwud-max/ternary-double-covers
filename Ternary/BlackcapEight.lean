import Ternary.BlackcapTests

/-! The five upper endpoints, and a split by the shorter length. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
set_option maxHeartbeats 68000000

theorem page_08 : auditPair 0 8=true := by decide +kernel
theorem page_17 : auditPair 1 7=true := by decide +kernel
theorem page_26 : auditPair 2 6=true := by decide +kernel
theorem page_35 : auditPair 3 5=true := by decide +kernel
theorem page_44 : auditPair 4 4=true := by decide +kernel

theorem test_pass {u v : Nat} (hu : u≤v) (hm : u+v≤8) : auditPair u v=true := by
  have h : u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · have e : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 ∨ v=8 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact page_00
    exact page_01
    exact page_02
    exact page_03
    exact page_04
    exact page_05
    exact page_06
    exact page_07
    exact page_08
  · have e : v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 ∨ v=7 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exact page_11
    exact page_12
    exact page_13
    exact page_14
    exact page_15
    exact page_16
    exact page_17
  · have e : v=2 ∨ v=3 ∨ v=4 ∨ v=5 ∨ v=6 := by omega
    rcases e with rfl|rfl|rfl|rfl|rfl
    exact page_22
    exact page_23
    exact page_24
    exact page_25
    exact page_26
  · have e : v=3 ∨ v=4 ∨ v=5 := by omega
    rcases e with rfl|rfl|rfl
    exact page_33
    exact page_34
    exact page_35
  · have e : v=4 := by omega
    rcases e with rfl
    exact page_44

end Ternary.Blackcap
