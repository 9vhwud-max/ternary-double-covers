import Ternary.DarterNine

/-! The same comparison through dimension sixteen. -/
namespace Ternary.Darter
open Lower Chart
set_option maxHeartbeats 2480000
set_option maxRecDepth 4096

open Joint hiding row
open Wigeon Dunlin
open Hazel (sumCuts)
variable {d n m k : Nat} {L : List (Box (d+1))}

theorem range12 : Profile 11 1832 3454 10028 8 :=
  advance (fun _ h => size11 h) Tanager.depth12 (by decide) (by decide)

theorem size12 {M : List (Box 12)} (h : Double M) : 3454≤M.length := (range12 M h).1

theorem range13 : Profile 12 3454 6528 21956 10 :=
  advance (fun _ h => size12 h) Tanager.depth13 (by decide) (by decide)

theorem size13 {M : List (Box 13)} (h : Double M) : 6528≤M.length := (range13 M h).1

theorem range14 : Profile 13 6528 12368 47385 7 :=
  advance (fun _ h => size13 h) Tanager.depth14 (by decide) (by decide)

theorem size14 {M : List (Box 14)} (h : Double M) : 12368≤M.length := (range14 M h).1

theorem range15 : Profile 14 12368 23489 101114 18 :=
  advance (fun _ h => size14 h) Tanager.depth15 (by decide) (by decide)

theorem size15 {M : List (Box 15)} (h : Double M) : 23489≤M.length := (range15 M h).1

theorem range16 : Profile 15 23489 44708 213759 9 :=
  advance (fun _ h => size15 h) Tanager.depth16 (by decide) (by decide)

theorem size16 {M : List (Box 16)} (h : Double M) : 44708≤M.length := (range16 M h).1

end Ternary.Darter
