import Ternary.DarterTransfer

/-! Six to eleven dimensions, including 277, 519 and 974. -/
namespace Ternary.Darter
open Lower Chart
set_option maxHeartbeats 2480000
set_option maxRecDepth 4096

open Joint hiding row
open Wigeon Dunlin
open Hazel (sumCuts)
variable {d n m k : Nat} {L : List (Box (d+1))}

theorem range7 : Profile 6 79 148 108 9 :=
  advance (fun _ h => Galah.lower6 h) Tanager.seven (by decide) (by decide)

theorem size7 {M : List (Box 7)} (h : Double M) : 148≤M.length := (range7 M h).1

theorem range8 : Profile 7 148 277 319 7 :=
  advance (fun _ h => size7 h) Tanager.eight (by decide) (by decide)

theorem size8 {M : List (Box 8)} (h : Double M) : 277≤M.length := (range8 M h).1

theorem range9 : Profile 8 277 519 818 7 :=
  advance (fun _ h => size8 h) Tanager.nine (by decide) (by decide)

theorem size9 {M : List (Box 9)} (h : Double M) : 519≤M.length := (range9 M h).1

theorem range10 : Profile 9 519 974 1958 4 :=
  advance (fun _ h => size9 h) Tanager.depth10 (by decide) (by decide)

theorem size10 {M : List (Box 10)} (h : Double M) : 974≤M.length := (range10 M h).1

theorem range11 : Profile 10 974 1832 4494 4 :=
  advance (fun _ h => size10 h) Tanager.depth11 (by decide) (by decide)

theorem size11 {M : List (Box 11)} (h : Double M) : 1832≤M.length := (range11 M h).1

end Ternary.Darter
