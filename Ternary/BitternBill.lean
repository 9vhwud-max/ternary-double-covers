import Ternary.BitternBound

/-! Two simultaneous thresholds for any putative 511-box cover. -/
namespace Ternary.Bittern
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Larch Wigeon Falcon Dunlin
open Hazel (sumCuts cut_add cut_mul)

theorem discount2 {A : List (Box 6)} (h : Double A) : loss A≤2*hits A := by
  have := floor h
  unfold loss hits; split <;> omega

theorem occurrences34 {L : List (Box 8)} (h : Double L) :
    34*shortage L ≤ sumCuts (sumCuts hits) L ∧
    120*shortage L ≤ sumCuts (sumCuts hits) L+86 := by
  have r : sumCuts (fun _ => 21*182) L ≤ sumCuts (fun B => sumCuts rate B+sumCuts loss B) L := by
    apply integrate h; intro B hb
    rw [←cut_add]
    exact Hazel.cut_ge hb (fun H _ => by unfold loss; omega)
  rw [constant,cut_add] at r
  have p : sumCuts (sumCuts loss) L ≤ sumCuts (fun B => 2*sumCuts hits B) L := by
    apply integrate h; intro B hb
    rw [← cut_mul]
    exact integrate hb (fun H hv => discount2 hv)
  rw [cut_mul] at p
  have := assess_upper h
  unfold assess at this
  unfold shortage; omega

theorem obstacle {L : List (Box 9)} (h : Double L) (k : L.length≤511) :
    238+476*(W L-7371) ≤ sumCuts (sumCuts (sumCuts hits)) L ∧
    1680*(W L-7371) ≤ sumCuts (sumCuts (sumCuts hits)) L+1482 := by
  have u : sumCuts (fun B => 34*shortage B) L ≤ sumCuts (sumCuts (sumCuts hits)) L :=
    integrate h (fun _ hv => (occurrences34 hv).1)
  have v : sumCuts (fun B => 120*shortage B) L ≤
      sumCuts (fun B => sumCuts (sumCuts hits) B+86) L :=
    integrate h (fun _ hv => (occurrences34 hv).2)
  rw [cut_mul] at u
  rw [cut_add,constant,cut_mul] at v
  have := (obstruction h k).1
  omega

theorem sparse237 {L : List (Box 9)} (h : Double L)
    (k : sumCuts (sumCuts (sumCuts hits)) L≤237) : 512 ≤ L.length := by
  apply Nat.le_of_not_lt; intro bad
  have := (obstacle h (by omega)).1
  omega

end Ternary.Bittern
