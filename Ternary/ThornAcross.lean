import Ternary.ThornPaths
import Ternary.ThornTails

/-! Reconstruct the entire joint table using both distinguished cuts. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {f : Mat} {w : Rail} {y z : Band}

structure Across (f : Mat) : Prop where
  lo : f.slot.base ≤ f.ju.tot
  hi : f.ju.tot ≤ f.slot.top
  few : f.ju.tot ≤ 66 → f.b.o = 0
  small : f.ju.tot ≤ 68 → 7 ≤ f.jv.r.z ∧ 5 ≤ f.jv.l.h ∧ 5 ≤ f.jv.r.h
  pay : 144 ≤ 2*f.ju.tot + f.ju.r.h
  other : 432 ≤ 2*f.rSum + f.pool.d.t
  rank : 486 ≤ jointPrice f
  rows : acceptsRow jGoal jShelf f.jv.id (Band.mk f.b f.d).id f.ju.tot = true

theorem Mat.account (h : f.ranks.sum = 41) :
    f.ju.tot+f.rSum = 205+f.slot.x.K-f.slot.n ∧
    f.ju.tot = 41+f.b.z+f.b.o+f.b.t+(f.slot.x.r-f.slot.l)+f.d.z+f.d.o+f.d.t+f.slot.x.z := by
  simp only [Counts.sum,Mat.ranks] at h
  simp only [Mat.ju,Mat.jv,Band.tot,Band.plus,Col.tot,Col.plus,Mat.rSum,Col.inc,
    Counts.K,Mat.slot,Mat.ranks,Slot.n]
  omega

theorem Across.fees (p : Across f) (t : f.ranks.sum = 41) :
    (67 ≤ f.ju.tot ∨ f.b.o = 0) ∧
    (69 ≤ f.ju.tot ∨ (7 ≤ f.slot.i+f.d.z ∧
      f.b.t+5 ≤ f.slot.x.t-f.slot.k+f.slot.x.r-f.slot.l) ∧
      f.d.t+5 ≤ f.slot.l+f.slot.x.z) ∧
    144+f.d.t ≤ 2*f.ju.tot+f.slot.l+2*f.slot.x.z ∧
    432+2*f.ju.tot ≤ 2*(205+f.slot.x.K-f.slot.n)+f.d.t+6*f.slot.x.z := by
  have a := (Mat.account t).1
  have b := p.pay
  have c := p.other
  refine ⟨?_,?_,?_,?_⟩
  · exact (Nat.le_total 67 f.ju.tot).elim Or.inl (fun e => by
      by_cases d : f.ju.tot ≤ 66
      · exact Or.inr (p.few d)
      exact Or.inl (by omega))
  · by_cases d : f.ju.tot ≤ 68
    · right
      have e := p.small d
      simp only [Mat.jv,Col.plus,Mat.slot,Mat.ranks] at e ⊢
      omega
    exact Or.inl (by omega)
  · change 144 ≤ 2*f.ju.tot+(f.c.h+f.d.h+f.d.h) at b
    have d : f.slot.l = f.c.h+f.d.t := rfl
    have e : f.slot.x.z = f.d.h := rfl
    omega
  · change 432 ≤ 2*f.rSum + (f.d.t+6*f.d.h) at c
    have e : f.slot.x.z = f.d.h := rfl
    omega

theorem Across.select (p : Across f) (t : f.ranks.sum=41) :
    Thorn.select f.slot (f.b.z,f.d.z) (f.b.o,f.d.o) (f.b.t,f.d.t) = true := by
  obtain ⟨e,m,i,j⟩ := p.fees t
  unfold Thorn.select
  dsimp only
  rw [← (Mat.account t).2,Mat.recover]
  simp only [p.rows,decide_eq_true p.rank,decide_eq_true p.lo,decide_eq_true p.hi,
    decide_eq_true i,decide_eq_true j,Bool.and_true,Bool.true_and]
  simpa [and_assoc] using And.intro e m

theorem Aligned.entries (a : Aligned f w) (p : Across f) (t : f.ranks.sum=41) :
    (f.b.z,f.d.z) ∈ first f.slot w ∧
    (f.b.o,f.d.o) ∈ second f.slot w ∧
    (f.b.t,f.d.t) ∈ last f.slot w := by
  have u := a.total
  have v := a.top
  have b := a.both
  have g := a.full
  simp only [band_le,Mat.iu,Mat.ib,Mat.iv,Band.plus,Col.plus] at u v b g
  obtain ⟨e,m,i,j⟩ := p.fees t
  have h := p.hi
  have k := p.lo
  have q : f.slot.x.b-f.slot.i=f.a.o+f.b.z ∧
      f.slot.x.c-f.slot.j=f.a.t+f.b.o ∧ f.slot.x.t-f.slot.k=f.a.h+f.b.t := by
    simp only [Mat.slot,Mat.ranks]; omega
  refine ⟨List.mem_filter.mpr ⟨?_,?_⟩,List.mem_filter.mpr ⟨?_,?_⟩,
    List.mem_filter.mpr ⟨?_,?_⟩⟩
  · rw [q.1]
    change _ ∈ splitAt w.mode _ (f.c.o+f.d.z) _ _ _ _
    apply split_in <;> intros <;> first | omega | grind
  · simp; omega
  · rw [q.2.1]
    change _ ∈ splitAt w.mode _ (f.c.t+f.d.o) _ _ _ _
    apply split_in <;> intros <;> first | omega | grind
  · simp; omega
  · rw [q.2.2]
    change _ ∈ splitAt w.mode _ (f.c.h+f.d.t) _ _ _ _
    apply split_in <;> intros <;> first | omega | grind
  · simp; omega

theorem Pivot.built (t : Pivot f y z) (p : Across f) : f ∈ joined f.slot := by
  obtain ⟨w,a⟩ := t.aligned
  obtain ⟨b,c,d⟩ := a.entries p t.mass
  refine List.mem_flatMap.mpr ⟨w,a.available,?_⟩
  have hn {α : Type} {l : List α} {x} (h : x ∈ l) : l.isEmpty = false := by
    cases l <;> simp_all only [List.not_mem_nil,List.isEmpty_cons]
  simp only [combine,hn b,hn d,Bool.false_eq_true,ite_false]
  exact List.mem_flatMap.mpr ⟨_,b,List.mem_flatMap.mpr ⟨_,c,
    List.mem_filterMap.mpr ⟨_,d,by rw [p.select t.mass]; simp [Mat.recover]⟩⟩⟩

end Ternary.Thorn
