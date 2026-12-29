import Ternary.ParrotbillRegion

/-! Exact prices on all partial assignments by splitting down to the guarded leaves. -/
namespace Ternary.Parrotbill
open Lower Chart
set_option maxHeartbeats 3010000
set_option maxRecDepth 4096

open Active hiding Path
open DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Rosella Rufous Cisticola
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
variable {n : Nat} {X Y : Path (Fin n)} {u : Cut} {i : Fin n} {f : Fin n → Fin d}
open Broadbill Fernbird Songlark
theorem backed {X : Path (Fin n)} (q : Region f A M) (s : Valid X) :
    2^(d-X.length)≤Songlark.weight f A M X := by
  have k := fits_region q
  have w := length_le s
  by_cases z : X.length=n
  · exact leaf_price q s z
  obtain ⟨j,e⟩ := can_grow (X:=X) (by omega)
  have t := four_mono (fun u => backed q (valid_more s e u))
  rw [taxed _ _ _ _ _ (by omega)] at t
  simp only [Greylag.four,List.length_cons] at t
  rw [binary (show X.length<d by omega)]
  omega
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

theorem cushion (q : Region f A M) (r : Valid X) :
    2^(d-X.length)+Songlark.toll f A M X = Songlark.weight f A M X := by
  have := backed q r
  unfold Songlark.toll;omega

theorem share (q : Region f A M) (r : Valid X) (e : Free X i) :
    Greylag.four (fun u => Songlark.toll f A M ((i,u)::X))=2*Songlark.toll f A M X := by
  have m := length_le (valid_more r e none)
  simp only [List.length_cons] at m
  have a := fits_region q
  have z := taxed f A M X i (by omega)
  have y (u : Cut) := (cushion q (valid_more r e u)).symm
  simp only [y,List.length_cons,four_add] at z
  have t : Greylag.four (fun _ => 2^(d-(X.length+1)))=2*2^(d-X.length) := by
    rw [binary (by omega : X.length<d)];simp only [Greylag.four];omega
  rw [t,←cushion q r] at z
  omega

end Ternary.Parrotbill
