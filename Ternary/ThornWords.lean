import Ternary.ThornGather

/-! Transfer the packed comparisons via sixteen-entry tables. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def Col.pairTree (c : Col) : P2 := ((c.z,c.o),(c.t,c.h))
def Mat.tree (m : Mat) : P4 :=
  ((m.a.pairTree,m.b.pairTree),(m.c.pairTree,m.d.pairTree))

theorem Mat.treeMass (m : Mat) : mass4 m.tree = m.tot := by
  simp only [Mat.tree,Col.pairTree,mass4,c40,c41,c42,c43,c44,Mat.tot,Col.tot]
  omega

theorem Mat.treeID (m : Mat) : Cedar.pack m.tree = m.id := by
  simp only [Mat.tree,Col.pairTree,Cedar.pack,Cedar.byte,Mat.id,Col.id]
  omega

theorem Mat.inCap {a b : Mat} (h : a.ltEq b=true) (p : b.tot<128) :
    within a.id b.id=true := by
  rw [← Mat.treeID,← Mat.treeID]
  apply sub_ok
  · simp only [Mat.tree,Col.pairTree,P0,fits4,Xylem.fits,Bool.and_eq_true]
    rw [Mat.order] at h
    repeat' first | constructor | (apply decide_eq_true; omega)
  · rwa [Mat.treeMass]

theorem Mat.tidy {m : Mat} (p : m.tot<128) : within 0 m.id=true := by
  let e : Col := ⟨0,0,0,0⟩
  have t : (Mat.mk e e e e).ltEq m=true := by simp [Mat.order,e]
  exact Mat.inCap t p

def Band.pad (x : Band) : Mat := ⟨x.l,x.r,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩
theorem Band.padTot (x : Band) : x.pad.tot=x.tot := rfl
theorem Band.padID (x : Band) : x.pad.id=x.id := rfl

theorem Band.inCap {a b : Band} (h : a.ltEq b=true) (p : b.tot<128) :
    within a.id b.id=true := by
  rw [← Band.padID,← Band.padID]
  apply Mat.inCap
  · simp only [Band.pad,Mat.order]
    rw [band_le] at h
    omega
  · rwa [Band.padTot]

theorem Band.tidy {x : Band} (p : x.tot<128) : within 0 x.id=true := by
  rw [← Band.padID]
  exact Mat.tidy (by rwa [Band.padTot])

theorem Mat.maximal (m : Mat) : m.peak.tot ≤ 2*m.tot := by
  simp only [Mat.tot,Mat.peak,Col.peak,Col.tot]; omega

end Ternary.Thorn
