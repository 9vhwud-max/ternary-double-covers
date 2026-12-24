import Ternary.ThornRated
import Ternary.ThornRails

/-! Recover the actual rank profile and the degrees of the marked axis. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {f : Mat} {s : Slot} {y z : Band}

theorem band_le {x y : Band} : x.ltEq y = true ↔
    x.l.z ≤ y.l.z ∧ x.l.o ≤ y.l.o ∧ x.l.t ≤ y.l.t ∧ x.l.h ≤ y.l.h ∧
    x.r.z ≤ y.r.z ∧ x.r.o ≤ y.r.o ∧ x.r.t ≤ y.r.t ∧ x.r.h ≤ y.r.h := by
  simp [Band.ltEq,Col.ltEq,and_assoc]

theorem grade_mono {x y : Band} (h : x.ltEq y = true) :
    x.grade.under y.grade = true := by
  rw [grade_le]
  have := band_le.mp h
  unfold Band.grade
  dsimp only
  omega

theorem grade_tot (x : Band) : x.grade.total = x.tot := by
  simp only [Grade.total,Band.grade,Band.tot,Col.tot]
  omega

theorem grade_plus (x y : Band) : (x.plus y).grade = x.grade.plus y.grade := by
  simp only [Band.plus,Col.plus,Band.grade,Grade.plus,Grade.mk.injEq]
  repeat' first | rfl | constructor | omega

theorem band_plus (x y : Band) : (x.plus y).tot = x.tot+y.tot := by
  simp only [Band.tot,Band.plus,Col.plus,Col.tot]
  omega

theorem Mat.v_eq (f : Mat) : f.slot.v = f.iv.grade := by
  simp only [Mat.slot,Slot.v,Mat.ranks,Mat.iv,Col.plus,Band.grade,Grade.mk.injEq]
  repeat' first | rfl | constructor | omega

theorem Mat.u_eq (f : Mat) : f.slot.u = f.iu.grade := by
  rw [Slot.u,Mat.v_eq,Mat.iu,grade_plus]
  rfl

theorem Mat.n_eq (h : f.ranks.sum = 41) : f.slot.n = f.iu.tot := by
  simp only [Counts.sum,Mat.ranks] at h
  simp only [Mat.slot,Slot.n,Mat.ranks,Mat.iu,Mat.iv,Band.plus,Col.plus,Band.tot,Col.tot]
  omega

structure Pivot (f : Mat) (y z : Band) : Prop where
  mass : f.ranks.sum = 41
  fy : Fair y.grade
  fz : Fair z.grade
  sy : y.tot ≤ 22 → y ∈ thin
  sz : z.tot ≤ 22 → z ∈ thin
  ord : y.tot ≤ z.tot
  px : seed.ltEq f.iv = true
  py : y.ltEq f.iv = true
  pz : z.ltEq f.iv = true
  sum : f.iu = (seed.plus y).plus z
  last : 144 ≤ 2*f.iu.tot + f.iu.r.h

theorem Pivot.rated (p : Pivot f y z) : Rated f.slot y.grade z.grade := by
  have a := Mat.n_eq p.mass
  refine ⟨p.fy,p.fz,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Mat.v_eq]; exact grade_mono p.py
  · rw [Mat.v_eq]; exact grade_mono p.pz
  · rw [Mat.v_eq]; exact grade_mono p.px
  · rw [grade_tot,grade_tot]; exact p.ord
  · rw [Mat.u_eq,p.sum,grade_plus,grade_plus]; rfl
  · rw [a,p.sum,band_plus,band_plus,grade_tot,grade_tot]; rfl
  · rw [a,Mat.u_eq]; exact p.last

theorem Pivot.accepted (p : Pivot f y z) : accepts f.slot = true := by
  have h := p.rated
  have e := grade_le.mp h.us
  have d : 6 ≤ f.slot.x.r-f.slot.l+f.slot.x.z ∧ 6 ≤ f.slot.x.t-f.slot.k+f.slot.l := ⟨e.2.2.2.2,e.2.2.2.1⟩
  have l : f.slot.l ≤ f.slot.x.r := by
    simp only [Mat.slot,Mat.ranks]
    omega
  unfold accepts
  rw [decide_eq_true l,decide_eq_true d.1,decide_eq_true d.2,decide_eq_true h.last,
    decide_eq_true h.qual.1,h.qual.2]
  rfl

theorem Pivot.scan (p : Pivot f y z) : f.slot ∈ scanRanks f.ranks f.slot.n := by
  have h := p.rated
  have a := grade_le.mp h.us
  have d : 9 ≤ f.slot.x.b-f.slot.i+f.slot.j := a.2.1
  have b : f.slot.i ≤ f.slot.x.b ∧ f.slot.j ≤ f.slot.x.c ∧
      f.slot.k ≤ f.slot.x.t ∧ f.slot.l ≤ f.slot.x.r := by
    simp only [Mat.slot,Mat.ranks]
    omega
  have e : f.slot.n = 41+f.slot.i+f.slot.j+f.slot.k+f.slot.l+f.slot.x.z := rfl
  have x : f.slot.n ≤ 64 → f.slot.i = 0 ∧ f.slot.k = 0 := by
    intro w
    have q := h.room
    rw [h.short w] at q
    simp only [optimum] at q
    omega
  have u := h.two
  have ib : f.slot.i ≤ (if f.slot.n ≤ 64 then 0 else if f.slot.n < 67 then min 2 f.slot.x.b else f.slot.x.b) := by
    split
    · exact Nat.le_of_eq (x (by assumption)).1
    split
    · have := u (by assumption); omega
    · exact b.1
  have ik : f.slot.n ≤ 64 → f.slot.k=0 := fun a => (x a).2
  change f.slot ∈ scanRanks f.slot.x f.slot.n
  unfold scanRanks
  refine List.mem_flatMap.mpr ⟨f.slot.i,segment_in (by omega) ib,?_⟩
  refine List.mem_flatMap.mpr ⟨f.slot.j,segment_in (by omega) (by omega),?_⟩
  dsimp only
  refine List.mem_filterMap.mpr ⟨f.slot.k,segment_in (by omega) (by split; exact Nat.le_of_eq (ik (by assumption)); omega),?_⟩
  rw [show f.slot.n-41-f.slot.x.z-f.slot.i-f.slot.j-f.slot.k = f.slot.l by omega]
  change (if f.slot.n == f.slot.n && accepts f.slot then some f.slot else none) = some f.slot
  simp [p.accepted]

theorem Pivot.included (p : Pivot f y z) (e : eligible f.ranks=true) (v : f.ranks.vol=486)
    (k : startRank f.slot.n ≤ f.ranks.K) : f.slot ∈ openings f.slot.n :=
  List.mem_flatMap.mpr ⟨_,profiles_in p.mass v k e,p.scan⟩

end Ternary.Thorn
