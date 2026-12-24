import Ternary.ThornTransverse

/-! Register a residual cut, without discarding any large child. -/
namespace Ternary.Thorn
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar Quill
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


def Mat.label (x : Mat) : Label := ⟨x.tot,x.id⟩

structure Confirmed (f : Mat) (p : Part) (x : Mat) : Prop where
  record : Registered rGoal (trimmed rShelf f.peak.id) (p.V f).id x.label
  minimum : x.tot=21 → within rGoal f.peak.id=true ∧ 9 ≤ f.b.z+p.b.1
  cheap : x.tot=22 → known f x
  rent : 48 ≤ 2*x.tot+x.d.t

variable {f x y z : Mat} {p : Part}

theorem confirm {A : List (Box 4)} (h : Double A) (l : Rlink (tri (table A)))
    (m : f.tot=41) (d : p.fits f) (c : (tri (table A)).ltEq (p.V f)=true) :
    Confirmed f p (tri (table A)) := by
  obtain ⟨w,e⟩ := Part.basis d
  have i := Mat.inCap c (by omega)
  have t := f.maximal
  have k := Mat.inCap (Mat.up c e) (by omega)
  have a := c
  rw [Mat.order] at a
  have s : (tri (table A)).tot ≤ (p.V f).tot := by simp only [Mat.tot,Col.tot]; omega
  have b (u : (tri (table A)).tot=22) : known f (tri (table A)) := by
    rw [tri_size] at u
    have q := (small22 h u).r l
    exact ⟨List.mem_filter.mpr ⟨q.1,k⟩,List.mem_filter.mpr ⟨q.2,k⟩⟩
  have r (u : (tri (table A)).tot=21) :=
    (small21 h ((tri_size _).symm.trans u)).r l
  refine ⟨⟨?_,fun u => (r u).1,fun u => (b u).1,i,Mat.tidy (by omega)⟩,?_,b,tri_pay h⟩
  · simp only [Mat.label,tri_size]; exact four_exact.2 _ h
  · intro u
    rw [(r u).1] at k
    refine ⟨k,?_⟩
    change 9 ≤ (p.V f).b.z
    rw [← (r u).2]
    exact a.2.2.2.2.1

theorem present (a : Confirmed f p x) (b : Confirmed f p y) (c : Confirmed f p z)
    (e : p.U f=(x.plus y).plus z) (d : p.fits f) (l : f.slot.base ≤ p.n f) : Seen f p := by
  have n : p.n f=x.tot+y.tot+z.tot := by rw [Part.n,e,Mat.plusTotal,Mat.plusTotal]
  have q {u} (s : Confirmed f p u) : 21 ≤ u.tot := s.record.lo
  have i := q a; have j := q b; have k := q c
  refine ⟨d,l,?_,?_,?_,?_⟩
  · intro w
    rcases (show x.tot=21 ∨ y.tot=21 ∨ z.tot=21 by omega) with v|v|v
    · exact a.minimum v
    · exact b.minimum v
    · exact c.minimum v
  · intro w t
    have no {u} (s : Confirmed f p u) : u.tot ≠ 21 := fun v => w (s.minimum v).1
    have := no a; have := no b; have := no c
    exact ⟨x,y,z,e,a.cheap (by omega),b.cheap (by omega),c.cheap (by omega)⟩
  · rw [n]
    apply accept_sum a.record b.record c.record
    have t := congrArg Mat.id e
    rw [Part.U,Mat.plusID,Mat.plusID,Mat.plusID] at t
    exact t
  · have := a.rent; have := b.rent; have := c.rent
    rw [e]
    change 144 ≤ 2*p.n f + (x.d.t+y.d.t+z.d.t)
    omega

theorem Marked.seen {L : List (Box 5)} {v : Fin 3} (h : Marked L v)
    (k : Fin 4) (t : k.val<3) (d : p.fits (matrix L))
    (a : p.A (matrix L)=tri (Cedar.project (grid L) k.castSucc).1)
    (b : p.B (matrix L)=tri (Cedar.project (grid L) k.castSucc).2) :
    Seen (matrix L) p := by
  have c (u) : Confirmed (matrix L) p (Rcut L k.castSucc u) := by
    apply confirm (restrict_double h.cover _ _) (h.side k t _) h.mass d
    rw [Part.V,a,b]
    exact cut_tri_le _ _ _
  have e : p.U (matrix L)=((Rcut L k.castSucc 0).plus
      (Rcut L k.castSucc 1)).plus (Rcut L k.castSucc 2) := by
    rw [Part.U,Part.V,a,b,cut_tri]
  apply present (c 0) (c 1) (c 2) e d
  rw [Part.n,e,Mat.plusTotal,Mat.plusTotal,cut_volume]
  exact h.bound _

end Ternary.Thorn
