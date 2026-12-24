import Ternary.ThornTrack

/-! Completeness of the three modes and of each rank split. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {f : Mat} {w : Rail} {x y z : Band}

def Mat.ib (f : Mat) : Band := ⟨f.c,f.d⟩

theorem joint_cap {u : Band} (a : x.ltEq u = true) (b : y.ltEq u = true) :
    (x.join y).ltEq u = true := by
  simp only [band_le,Band.join,Col.join] at a b ⊢
  omega

theorem augmented (x y : Band) : x.ltEq (x.plus y) = true := by
  simp [band_le,Band.plus,Col.plus]

theorem cap_other (e : x.plus y=z.plus w') (a : w'.ltEq x = true) :
    y.ltEq z = true := by
  simp only [band_le,Band.plus,Col.plus,Band.mk.injEq,Col.mk.injEq] at a e ⊢
  omega

structure Aligned (f : Mat) (w : Rail) : Prop where
  available : w ∈ rails f.slot
  total : w.u.ltEq f.iu = true
  top : w.v.ltEq f.iv = true
  both : w.mode ≠ 0 → f.ib.ltEq w.u = true
  full : w.mode = 2 → f.iu = w.u

theorem Pivot.aligned (p : Pivot f y z) : ∃ w, Aligned f w := by
  have a := p.rated
  by_cases d : 67 ≤ f.slot.n
  · refine ⟨free,?_,?_,p.px,by simp [free],by simp [free]⟩
    · simp [rails,d]
    · rw [p.sum]
      simp only [free,band_le,Band.plus,Col.plus]
      omega
  have e := a.middle (by omega)
  have hy := alternatives_in (p.sy (by rwa [grade_tot] at e))
  have left : f.slot.left.diff y.grade = z.grade := by
    rw [a.leftover]
    simp [Grade.diff,Grade.plus]
  have entry := List.mem_filter.mpr ⟨p.fy.small e,a.possible⟩
  by_cases hz : 23 ≤ z.grade.total
  · refine ⟨openEnd y,?_,?_,joint_cap p.px p.py,?_,by simp [openEnd]⟩
    · unfold rails
      rw [ite_eq_right d]
      refine List.mem_flatMap.mpr ⟨y.grade,entry,?_⟩
      rw [left,ite_eq_left hz]
      exact List.mem_map.mpr ⟨_,hy,rfl⟩
    · rw [p.sum]; exact augmented _ _
    · exact fun _ => cap_other p.sum p.pz
  · have hz' := alternatives_in (p.sz (by rw [grade_tot] at hz; omega))
    refine ⟨closedEnd y z,?_,?_,joint_cap (joint_cap p.px p.py) p.pz,?_,fun _ => p.sum⟩
    · unfold rails
      rw [ite_eq_right d]
      refine List.mem_flatMap.mpr ⟨y.grade,entry,?_⟩
      rw [left,ite_eq_right hz]
      exact List.mem_flatMap.mpr ⟨_,hy,List.mem_map.mpr ⟨_,hz',rfl⟩⟩
    · rw [p.sum]
      simp [closedEnd,band_le]
    · intro
      change f.ib.ltEq ((seed.plus y).plus z) = true
      rw [← p.sum]
      simp [band_le,Mat.ib,Mat.iu,Band.plus,Col.plus]

theorem split_in {a b ul ur vl vr m e p : Nat}
    (l : ul ≤ a+2*b) (r : ur ≤ e+2*p)
    (lv : vl ≤ a+b) (rv : vr ≤ e+p)
    (c : m ≠ 0 → b ≤ ul ∧ p ≤ ur)
    (z : m = 2 → ul = a+2*b ∧ ur = e+2*p) :
    (e,p) ∈ splitAt m (a+e) (b+p) ul ur vl vr := by
  unfold splitAt
  split
  · rename_i h
    obtain ⟨h₁,h₂⟩ := c (by omega)
    obtain ⟨e₁,e₂⟩ := z h
    dsimp only
    rw [ite_eq_right (by omega)]
    exact List.mem_map.mpr ⟨p,segment_in (by omega) (by omega),by simp [e₂]⟩
  · have n : (b+p-ul) ≤ p ∨ m=0 := by
      by_cases h : m=0
      · exact Or.inr h
      · have := (c h).1; omega
    have u : p ≤ ur ∨ m=0 := by
      by_cases h : m=0
      · exact Or.inr h
      exact Or.inl (c h).2
    refine List.mem_flatMap.mpr ⟨p,segment_in (by split <;> omega) (by split <;> omega),?_⟩
    split
    · rename_i h; simp at h; omega
    · exact List.mem_map.mpr ⟨e,segment_in (by omega) (by omega),rfl⟩

theorem Mat.recover (f : Mat) :
    fuse f.slot (f.b.z,f.d.z) (f.b.o,f.d.o) (f.b.t,f.d.t)=f := by
  rcases f with ⟨⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩,⟨_,_,_,_⟩⟩
  simp only [fuse,Mat.slot,Mat.ranks,Mat.mk.injEq,Col.mk.injEq]
  repeat' first | rfl | constructor | omega

end Ternary.Thorn
