import Ternary.CanaryThreshold

/-! Three cardinality consequences. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)
theorem size10 {L : List (Box 10)} (h : Double L) : 961≤L.length := by
  have := sections (d:=9) (m:=512) (fun _ g => lower9 g) h
  have := Sandpiper.ten L h
  omega

theorem size11 {L : List (Box 11)} (h : Double L) : 1807≤L.length := by
  have := sections (d:=10) (m:=961) (fun _ g => size10 g) h
  have := Sandpiper.eleven L h
  omega

theorem size12 {L : List (Box 12)} (h : Double L) : 3407≤L.length := by
  have := sections (d:=11) (m:=1807) (fun _ g => size11 g) h
  have := Sandpiper.twelve L h
  omega

end Ternary.Canary
