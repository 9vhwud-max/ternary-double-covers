import Ternary.DunlinSqueeze

/-! A weighted second moment of pair ranks in dimension nine. -/
namespace Ternary.Dunlin
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Larch
open Wigeon

open Falcon

def weight (k : Nat) :=
  1+((7-k)*(6-k)+(k-7)*(k-6))/2

def moment (L : List (Box 9)) :=
  total L (fun b => weight (pairs b))

set_option maxHeartbeats 4400000 in
theorem moment_floor {L : List (Box 9)} (h : Double L) : 1413≤moment L := by
  let p := wide 5630 4092 2808 1776 992 448 128
  have r : ∀ k : Fin 10, 256*weight k.val=p k.val+2*2^k.val := by decide +kernel
  have g : (fun b : Box 9 => 256*weight (pairs b))=fun b => p (pairs b)+2*2^pairs b := by
    funext b; exact r ⟨pairs b,Nat.lt_succ_of_le (pairs_le b)⟩
  have z := congrArg (total L) g
  rw [total_scale,total_plus,total_scale,volume h] at z
  have k : 282740 < total L (fun b => p (pairs b)) := by
    simp only [p,wide,tariff,total_plus,total_scale]
    change 282740<5630*C L 0+4092*C L 1+2808*C L 2+1776*C L 3+992*C L 4+448*C L 5+128*C L 6
    refine squeeze ?_ ?_ ?_ ?_ ?_ ?_ (cut9 h).1 (cut9 h).2 (Hazel.mod32 h)
    · have := Hazel.base_price h; omega
    · exact wide_quote h P.lift.lift.lift rfl (by decide +kernel)
    · exact wide_quote h ex7.lift.lift rfl (by decide +kernel)
    · exact wide_quote h p7.lift.lift rfl (by decide +kernel)
    · exact wide_quote h p8.lift rfl (by decide +kernel)
    · exact wide_quote h q8.lift rfl (by decide +kernel)
  unfold moment; omega

end Ternary.Dunlin
