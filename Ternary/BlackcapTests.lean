import Ternary.BlackcapShared

/-! Kernel checks for all small page sizes. -/
namespace Ternary.Blackcap
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {p i j k m h : Nat}
set_option maxHeartbeats 68000000

theorem page_00 : auditPair 0 0=true := by decide +kernel
theorem page_01 : auditPair 0 1=true := by decide +kernel
theorem page_02 : auditPair 0 2=true := by decide +kernel
theorem page_03 : auditPair 0 3=true := by decide +kernel
theorem page_04 : auditPair 0 4=true := by decide +kernel
theorem page_05 : auditPair 0 5=true := by decide +kernel
theorem page_06 : auditPair 0 6=true := by decide +kernel
theorem page_07 : auditPair 0 7=true := by decide +kernel
theorem page_11 : auditPair 1 1=true := by decide +kernel
theorem page_12 : auditPair 1 2=true := by decide +kernel
theorem page_13 : auditPair 1 3=true := by decide +kernel
theorem page_14 : auditPair 1 4=true := by decide +kernel
theorem page_15 : auditPair 1 5=true := by decide +kernel
theorem page_16 : auditPair 1 6=true := by decide +kernel
theorem page_22 : auditPair 2 2=true := by decide +kernel
theorem page_23 : auditPair 2 3=true := by decide +kernel
theorem page_24 : auditPair 2 4=true := by decide +kernel
theorem page_25 : auditPair 2 5=true := by decide +kernel
theorem page_33 : auditPair 3 3=true := by decide +kernel
theorem page_34 : auditPair 3 4=true := by decide +kernel

end Ternary.Blackcap
