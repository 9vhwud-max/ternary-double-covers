import Ternary.ThornCuts
import Ternary.ThornAnswer

/-! Choose the marked row, then charge all nine transverse three-faces. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


theorem Band.swap (x y z : Band) : (x.plus y).plus z=(y.plus x).plus z := by
  simp only [Band.plus,Col.plus,Nat.add_comm]

theorem Band.swapTail (x y z : Band) : (x.plus y).plus z=(x.plus z).plus y := by
  simp only [Band.plus,Col.plus,Nat.add_right_comm]

theorem Band.choose (x : Fin 3 → Band) (v : Fin 3) :
    ∃ u w : Fin 3, (x u).tot ≤ (x w).tot ∧
      ((x 0).plus (x 1)).plus (x 2) = ((x v).plus (x u)).plus (x w) := by
  suffices h : ∃ u w : Fin 3,
      ((x 0).plus (x 1)).plus (x 2) = ((x v).plus (x u)).plus (x w) by
    obtain ⟨u,w,t⟩ := h
    rcases Nat.le_total (x u).tot (x w).tot with a|a
    · exact ⟨u,w,a,t⟩
    · exact ⟨w,u,a,t.trans (Band.swapTail _ _ _)⟩
  rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl
  · exact ⟨1,2,rfl⟩
  · exact ⟨0,2,Band.swap _ _ _⟩
  · exact ⟨0,1,(Band.swapTail _ _ _).trans (Band.swap _ _ _)⟩

variable {L : List (Box 5)} {v : Fin 3}

theorem Marked.pivot (h : Marked L v) : ∃ y z, Pivot (matrix L) y z := by
  obtain ⟨u,w,l,e⟩ := Band.choose (Bcut L 4) v
  have g : Bcut L 4 v=seed := congrArg band h.start
  have c (t : Fin 3) : (Bcut L 4 t).ltEq (matrix L).iv=true := cut_band_le L 4 t
  refine ⟨_,_,h.total,fair_case (restrict_double h.cover 4 u),fair_case (restrict_double h.cover 4 w),
    thin_case (restrict_double h.cover 4 u),thin_case (restrict_double h.cover 4 w),l,
    g ▸ c v,c u,c w,?_,band_rent h.cover (iu_sum L)⟩
  rw [iu_sum,e,g]

def charge3 (x : P3) := 9*c30 x + 10*c31 x + 6*c32 x

theorem fee3 {L : List (Box 3)} (h : Double L) : 54 ≤ charge3 (raw3 L) := by
  have p := plane h
  by_cases e : wt (raw3 L) = 11
  · have a := p.opt e
    simp only [small11,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with r|r|r <;> rw [r] <;> decide +kernel
  have t := p.floor
  have v := (Wren.sizes h).2
  rw [← raw_view] at v
  simp only [P0,Xylem.wt,charge3] at e t v ⊢
  omega

theorem add3_fee (x y : P3) : charge3 (add x y) = charge3 x + charge3 y := by
  simp only [P0,charge3,c30,c31,c32,add,shape]
  omega

def Band.fee (x : Band) :=
  9*(x.l.z+2*x.r.z) + 10*(x.l.o+2*x.r.o) + 6*(x.l.t+2*x.r.t)

theorem Band.add_fee (x y : Band) : (x.plus y).fee=x.fee+y.fee := by
  simp only [Band.plus,Col.plus,Band.fee]; omega

theorem band_fee {A : List (Box 4)} (h : Double A) : 162 ≤ (band (table A)).fee := by
  have a := (axis_row h 3).total
  change mass (table A).1 (table A).2 = _ at a
  have r : (band (table A)).fee=charge3 (mass (table A).1 (table A).2) := by
    simp only [P0,band,pack3,c30,c31,c32,Band.fee,Xylem.mass,add,shape,charge3]
    omega
  rw [r,a,add3_fee,add3_fee]
  exact Nat.add_le_add (Nat.add_le_add (fee3 (restrict_double h 3 0))
    (fee3 (restrict_double h 3 1))) (fee3 (restrict_double h 3 2))

theorem price {L : List (Box 5)} (h : Double L) :
    486 ≤ jointPrice (matrix L) := by
  have r (f : Mat) : jointPrice f=f.iu.fee := by
    simp only [jointPrice,Mat.iu,Mat.iv,Band.plus,Col.plus,Band.fee]
    omega
  rw [r,iu_sum,Band.add_fee,Band.add_fee]
  have d (v) : 162 ≤ (Bcut L 4 v).fee := band_fee (restrict_double h 4 v)
  have := d 0; have := d 1; have := d 2
  omega

end Ternary.Thorn
