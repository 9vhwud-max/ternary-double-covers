import Ternary.PoliolimnasPlane

/-! An integer price at most forty supports few full high lines. -/
namespace Ternary.Poliolimnas
open Lower Chart
set_option maxHeartbeats 2830000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Littleauk
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
def hits (f : Cube) := tri fun i => hot (f i)

def lanes (f : Cube) :=
  sq (fun j k => line (fun i => f i j k)) +
  sq (fun i k => line (fun j => f i j k)) +
  sq (fun i j => line (f i j))

theorem lane_cross (f : Cube) (i : Ltr) :
    sq (fun j k => line (fun i => f i j k))≤hot (f i) :=
  sq_le fun j k => under (fun i => f i j k) i

theorem lane_sum (f : Cube) :
    lanes f=sq (fun j k => line (fun i => f i j k)) + tri (fun i => bars (f i)) := by
  simp only [lanes,bars,sq,tri];omega

set_option maxHeartbeats 5600000 in
theorem table (a b c : Fin 10) (h : a.val+b.val+c.val≤20) :
    4*(min a.val (min b.val c.val)+best a.val+best b.val+best c.val)≤
      3*(a.val+b.val+c.val)+3 := by
  revert a b c;decide

theorem line_bound (f : Cube) (m : hits f≤20) : 4*lanes f≤3*hits f+3 := by
  have z := table ⟨_,Nat.lt_succ_of_le (hot_cap (f 0))⟩
    ⟨_,Nat.lt_succ_of_le (hot_cap (f 1))⟩ ⟨_,Nat.lt_succ_of_le (hot_cap (f 2))⟩ m
  dsimp only at z
  rw [lane_sum]
  have t := le3 (fun i => bars_le (f i))
  have := lane_cross f 0;have := lane_cross f 1;have := lane_cross f 2
  simp only [hits,tri] at t ⊢
  omega

theorem high_bound (a : Nat) : high a ≤ a/2 := by unfold high;split <;> omega

theorem accounted (f : Cube) : hits f ≤ box (fun i j k => f i j k/2) :=
  le3 fun _ => sq_le fun _ _ => high_bound _

theorem full_line_price (f : Cube) (w : box f≤40) :
    4*lanes f≤3*box (fun i j k => f i j k/2)+3 := by
  have y := accounted f
  have t : 2*box (fun i j k => f i j k/2)≤box f := by
    have h (i j k : Ltr) : 2*(f i j k/2)≤f i j k := by omega
    have r := le3 (fun i => sq_le (h i))
    simp only [sq_mul,mul3] at r
    exact r
  have := line_bound f (by omega)
  omega

end Ternary.Poliolimnas
