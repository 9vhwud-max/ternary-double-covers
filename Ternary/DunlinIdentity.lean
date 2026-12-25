import Ternary.DunlinMoment

/-! Exact transport identity between the two section depths. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

open Hazel (sumCuts cut_add cut_mul)
variable {d : Nat}

theorem integrate_eq {f g : List (Box d) → Nat} {L : List (Box (d+1))}
    (h : Double L) (u : ∀ B, Double B → f B=g B) :
    sumCuts f L=sumCuts g L :=
  Nat.le_antisymm (integrate h (fun _ h => Nat.le_of_eq (u _ h)))
    (integrate h (fun _ h => Nat.le_of_eq (u _ h).symm))

theorem transport {L : List (Box 9)} (h : Double L) :
    total L (fun b => Yarrow.step 9 (curve 8) (pairs b)) =
      27*(2*3^8)+128*sumCuts dep L := by
  refine (Yarrow.sections (curve 8) L).symm.trans ?_
  have g : sumCuts (fun B => 2*3^8+128*dep B) L=27*(2*3^8)+128*sumCuts dep L := by
    rw [cut_add,constant L (2*3^8),cut_mul]
  rw [← g]
  exact integrate_eq h (fun B h => depth_total h
    (by have := at8 B h; omega) (by decide +kernel))

theorem variance {L : List (Box 9)} (h : Double L) :
    2*moment L+sumCuts dep L=14*dep L := by
  let v := Yarrow.step 9 (curve 8)
  have r : ∀ i : Fin 10, 256*weight i.val+v i.val = 7*curve 9 i.val+2*2^i.val := by
    decide +kernel
  have f : (fun b : Box 9 => 256*weight (pairs b)+v (pairs b)) =
      fun b => 7*curve 9 (pairs b)+2*2^pairs b := by
    funext b; exact r ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩
  have z := congrArg (total L) f
  rw [total_plus,total_plus,total_scale,total_scale,total_scale,volume h,
    depth_total h (by have := at9 L h; omega) (by decide +kernel)] at z
  have t := transport h
  unfold v at z
  unfold moment; omega

end Ternary.Dunlin
