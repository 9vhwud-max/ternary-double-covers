import Ternary.DunlinIdentity

/-! Count ordered incidences of cheap six-dimensional restrictions. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

open Hazel (sumCuts cut_add cut_mul)

def hits (L : List (Box 6)) : Nat := if rate L<182 then 1 else 0
def loss (L : List (Box 6)) := 182-rate L
def shortage (L : List (Box 8)) := 313-dep L

theorem hits_iff {L : List (Box 6)} (h : Double L) : hits L=1 ↔ rare L := by
  unfold hits; rw [← low_iff h]
  split <;> simp_all

theorem discount {L : List (Box 6)} (h : Double L) : loss L ≤ 4*hits L := by
  have := low_floor h
  unfold loss hits; split <;> omega

theorem budget {L : List (Box 8)} (h : Double L) :
    68*shortage L ≤ sumCuts (sumCuts loss) L := by
  have r : sumCuts (fun _ => 21*182) L ≤ sumCuts (fun B => sumCuts rate B+sumCuts loss B) L := by
    apply integrate h; intro B hb
    rw [← cut_add]
    exact Hazel.cut_ge hb (fun H _ => by unfold loss; omega)
  rw [constant,cut_add] at r
  have := assess_upper h
  unfold assess at this
  unfold shortage; omega

theorem occurrences {L : List (Box 8)} (h : Double L) :
    17*shortage L ≤ sumCuts (sumCuts hits) L := by
  have r : sumCuts (sumCuts loss) L ≤ sumCuts (fun B => 4*sumCuts hits B) L := by
    apply integrate h; intro B hb
    rw [← cut_mul]
    exact integrate hb (fun H hv => discount hv)
  rw [cut_mul] at r
  have := budget h
  omega

end Ternary.Dunlin
