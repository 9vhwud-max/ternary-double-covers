import Ternary.DunlinRemainder

/-! Exact integer tradeoff between depth and the total over 504 ordered restrictions. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

open Hazel (sumCuts cut_add cut_mul)
def assess (L : List (Box 8)) := sumCuts (sumCuts rate) L

set_option maxHeartbeats 1200000 in
theorem assess_upper {L : List (Box 8)} (h : Double L) :
    assess L ≤ 240*dep L+16780 := by
  let k := Yarrow.step 8 (Yarrow.step 7 (tariff 14 10 6 3 1))
  let w := tariff 5263 3134 1564 600 144
  have r : ∀ i : Fin 9, 8*k i.val+w i.val=15*curve 8 i.val := by decide +kernel
  have eq : (fun b : Box 8 => 8*k (pairs b)+w (pairs b)) =
      fun b => 15*curve 8 (pairs b) := by
    funext b
    exact r ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩
  have p := congrArg (total L) eq
  rw [total_plus,total_scale,total_scale,depth_total h
        (by have := at8 L h; omega) (by decide +kernel)] at p
  have u : 62590 ≤ total L (fun b => w (pairs b)) := by
    simp only [w,tariff,total_plus,total_scale]
    exact margin h
  unfold assess
  rw [rate_sum]
  change 8*total L (fun b => Yarrow.step 8 (Yarrow.step 7 (tariff 14 10 6 3 1)) (pairs b))+
    total L (fun b => w (pairs b)) = _ at p
  omega

end Ternary.Dunlin
