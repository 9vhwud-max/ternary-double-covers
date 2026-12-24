import Ternary.ThornMoney

/-! Cutting one residual axis: the shifts and all four projected volumes. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

structure Part where
  a : Entry
  b : Entry
  c : Entry
  d : Entry

def Col.fits (x : Col) (p : Entry) : Prop := p.1 ≤ x.o ∧ p.2 ≤ x.t

def Part.fits (p : Part) (f : Mat) : Prop :=
  f.a.fits p.a ∧ f.b.fits p.b ∧ f.c.fits p.c ∧ f.d.fits p.d

def Part.l (p : Part) (f : Mat) := joinedView (offset f.a p.a) (offset f.b p.b)
def Part.r (p : Part) (f : Mat) := joinedView (offset f.c p.c) (offset f.d p.d)
def Part.see (p : Part) (f : Mat) := fullView (p.l f) (p.r f)

def Part.A (p : Part) (f : Mat) : Mat :=
  ⟨f.a.projectA p.a, f.b.projectA p.b, f.c.projectA p.c, f.d.projectA p.d⟩

def Part.B (p : Part) (f : Mat) : Mat :=
  ⟨f.a.projectB p.a, f.b.projectB p.b, f.c.projectB p.c, f.d.projectB p.d⟩

def Part.V (p : Part) (f : Mat) := (p.A f).plus (p.B f)
def Part.U (p : Part) (f : Mat) := (p.V f).plus (p.B f)
def Part.n (p : Part) (f : Mat) := (p.U f).tot

variable {f : Mat} {p : Part}

theorem offset_mem {x : Col} {v : Entry} (h : x.fits v) :
    offset x v ∈ variants x :=
  List.mem_flatMap.mpr ⟨_,segment_in (Nat.zero_le _) h.1,
    List.mem_map.mpr ⟨_,segment_in (Nat.zero_le _) h.2,rfl⟩⟩

theorem duplex_mem {x y : Col} {v w : Entry} (h : x.fits v) (q : y.fits w) :
    joinedView (offset x v) (offset y w) ∈ duplex x y :=
  List.mem_flatMap.mpr ⟨_,offset_mem h,List.mem_map.mpr ⟨_,offset_mem q,rfl⟩⟩

theorem Part.basis (h : p.fits f) :
    (p.V f).tot = f.tot ∧ (p.V f).ltEq f.peak=true := by
  simp only [Part.fits,Col.fits] at h
  simp only [Mat.order,Part.V,Part.A,Part.B,Mat.peak,Col.peak,Mat.tot,Col.tot,
    Mat.plus,Col.plus,Col.projectA,Col.projectB]
  omega

theorem Part.incidence (h : p.fits f) : (p.U f).weight = f.weight := by
  simp only [Part.fits,Col.fits] at h
  simp only [Part.U,Part.V,Part.A,Part.B,Mat.weight,Col.weight,Mat.plus,Col.plus,
    Col.projectA,Col.projectB]
  omega

theorem Part.serialize (p : Part) (f : Mat) :
    (p.see f).v=(p.V f).id ∧ (p.see f).b=(p.B f).id ∧ (p.see f).w=(p.B f).tot := by
  simp only [Part.see,Part.l,Part.r,joinedView,fullView,joinView,offset,
    Part.V,Part.A,Part.B,Mat.plus,Mat.id,Mat.tot]
  omega

theorem Part.count (h : p.fits f) (t : f.tot=41) :
    p.n f = 41+(p.l f).w+(p.r f).w := by
  rw [Part.n,Part.U,Mat.plusTotal,(Part.basis h).1,t,← (p.serialize f).2.2]
  simp [Part.see,fullView,joinView,Nat.add_assoc]

end Ternary.Thorn
