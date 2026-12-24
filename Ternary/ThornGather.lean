import Ternary.ThornLevels
import Ternary.ThornMoney
import Ternary.ThornTrack

/-! The maps from actual support tables commute with aggregation and preserve caps. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def pack3 (x : P3) : Col := ⟨c30 x,c31 x,c32 x,c33 x⟩
def pack2 (x : P2) : Col := ⟨c20 x,c21 x,c22 x,0⟩

def band (x : P4) : Band := ⟨pack3 x.1,pack3 x.2⟩
def tri (x : P4) : Mat := ⟨pack2 x.1.1,pack2 x.1.2,pack2 x.2.1,pack2 x.2.2⟩
def gather (x : Grid) : Mat := ⟨pack3 x.1.1,pack3 x.1.2,pack3 x.2.1,pack3 x.2.2⟩

theorem band_sum (x y : P4) : band (add4 x y) = (band x).plus (band y) := by
  simp only [P0,band,add4,add,shape,pack3,c30,c31,c32,c33,Band.plus,Col.plus,
    Band.mk.injEq,Col.mk.injEq]
  repeat' first | rfl | constructor | omega

theorem tri_sum (x y : P4) : tri (add4 x y) = (tri x).plus (tri y) := by
  simp only [P0,tri,add4,add,shape,pack2,c20,c21,c22,Mat.plus,Col.plus,
    Mat.mk.injEq,Col.mk.injEq]
  repeat' first | rfl | constructor | omega

theorem band_fit {x y : P4} (h : fits4 x y=true) : (band x).ltEq (band y)=true := by
  simp only [P0,fits4,Xylem.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [P0,band_le,band,pack3,c30,c31,c32,c33]
  omega

theorem tri_fit {x y : P4} (h : fits4 x y=true) : (tri x).ltEq (tri y)=true := by
  simp only [P0,fits4,Xylem.fits,Bool.and_eq_true,decide_eq_true_eq] at h
  simp only [P0,Mat.order,tri,pack2,c20,c21,c22]
  omega

theorem band_ranks (x : P4) :
    (band x).grade = ⟨c40 x,c41 x,c42 x,c43 x,c44 x⟩ := by
  simp only [P0,band,pack3,Band.grade,c30,c31,c32,c33,c40,c41,c42,c43,c44,Grade.mk.injEq]
  repeat' first | rfl | constructor | omega

theorem band_count (x : P4) : (band x).tot = mass4 x := by
  rw [← grade_tot,band_ranks]
  rfl

theorem tri_count (x : P4) : (tri x).tot = mass4 x := by
  simp only [P0,tri,pack2,c20,c21,c22,Mat.tot,Col.tot,mass4,c40,c41,c42,c43,c44]
  omega

theorem gather_hist (L : List (Box 5)) : (gather (grid L)).ranks = hist L := by
  have u := levels_eq L
  simp only [P0,levels,c40,c41,c42,c43,c44,Prod.mk.injEq] at u
  simp only [P0,gather,pack3,c30,c31,c32,c33,Mat.ranks,hist,Counts.mk.injEq]
  repeat' first | rfl | constructor | omega

theorem gather_count (u : Grid) : (gather u).tot=mass4 u.1+mass4 u.2 := by
  rw [← band_count,← band_count]
  simp only [gather,band,Mat.tot,Band.tot]
  omega

theorem Mat.tot_eq (f : Mat) : f.tot=f.ranks.sum := by
  simp only [Mat.tot,Col.tot,Mat.ranks,Counts.sum]; omega


end Ternary.Thorn
