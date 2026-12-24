import Ternary.ThornStamp

/-! Reassemble the three residual projections without relaxation. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

/-- Assign each singleton mask, and each missing direction of a doubleton,
to exactly one of the three residual cuts. -/
def Split (x : Col) (p q r : Entry) :=
  x.o=p.1+q.1+r.1 ∧ x.t=p.2+q.2+r.2

def Col.face (x : Col) (p : Entry) :=
  ((x.projectA p).plus (x.projectB p)).plus (x.projectB p)

theorem Split.pool {x : Col} {p q r : Entry} (h : Split x p q r) :
    x.pool=((x.face p).plus (x.face q)).plus (x.face r) := by
  unfold Split at h
  simp only [Col.pool,Col.face,Col.plus,Col.projectA,Col.projectB,Col.mk.injEq]
  repeat' first | rfl | constructor | omega

theorem pool_count {f : Mat} (m : f.tot=41) : f.pool.tot=f.rSum := by
  simp only [Mat.pool,Mat.tot,Col.tot,Col.pool,Mat.rSum,Col.inc] at *
  omega

theorem shared {f : Mat} {p q r : Part} (x : Seen f p) (y : Seen f q) (z : Seen f r)
    (m : f.tot=41) (a : Split f.a p.a q.a r.a) (b : Split f.b p.b q.b r.b)
    (c : Split f.c p.c q.c r.c) (d : Split f.d p.d q.d r.d) : Shared f p q r := by
  have e : f.pool=((p.U f).plus (q.U f)).plus (r.U f) := by
    rw [Mat.pool,a.pool,b.pool,c.pool,d.pool]
    rfl
  refine ⟨x,y,z,m,e,?_,?_,b.1⟩
  · rw [← pool_count m,e,Mat.plusTotal,Mat.plusTotal]
    rfl
  · simp only [Mat.mid,Col.mid,Part.see,fullView,joinView,Part.l,Part.r,joinedView,offset]
    unfold Split at a b c d
    omega

end Ternary.Thorn
