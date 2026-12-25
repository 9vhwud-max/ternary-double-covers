import Ternary.OuzelTwelve

/-! Integer rounding in the eight-dimensional sections of a 511-box cover. -/
namespace Ternary.Ouzel
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Godwit Rail

variable {A : List (Box 6)} {i j k l r s : Fin 6}

open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)

theorem occurrence23 {L : List (Box 8)} (h : Double L) :
    23*shortage L ≤ sumCuts (sumCuts hits) L := by
  have r : sumCuts (fun _ => 21*182) L ≤ sumCuts (fun B => sumCuts rate B+sumCuts loss B) L := by
    apply integrate h; intro B hb
    rw [←cut_add]
    exact Hazel.cut_ge hb (fun H _ => by unfold loss; omega)
  rw [constant,cut_add] at r
  have p : sumCuts (sumCuts loss) L ≤ sumCuts (fun B => 3*sumCuts hits B) L := by
    apply integrate h; intro B hb
    rw [← cut_mul]
    exact integrate hb (fun H hv => discount3 hv)
  rw [cut_mul] at p
  have := assess_upper h
  unfold assess at this
  unfold shortage; omega

theorem obstacle {L : List (Box 9)} (h : Double L) (k : L.length≤511) :
    161+322*(W L-7371) ≤ sumCuts (sumCuts (sumCuts hits)) L := by
  have u : sumCuts (fun B => 23*shortage B) L ≤ sumCuts (sumCuts (sumCuts hits)) L :=
    integrate h (fun _ hv => occurrence23 hv)
  rw [cut_mul] at u
  have := (obstruction h k).1
  omega

theorem sparse160 {L : List (Box 9)} (h : Double L)
    (k : sumCuts (sumCuts (sumCuts hits)) L≤160) : 512 ≤ L.length := by
  apply Nat.le_of_not_lt; intro bad
  have := obstacle h (by omega)
  omega

end Ternary.Ouzel
