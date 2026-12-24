import Ternary.ThornPart
import Ternary.ThornLabels

/-! Three width bills from the same sixteen entries. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

/-- A small row and its two annotations. -/
def known (f x : Mat) : Prop :=
    x.id ∈ trimmed rShelf f.peak.id ∧
    (x.id,x.weight,x.a.o) ∈ tags.filter (fun t => within t.1 f.peak.id)

def Boxed (f u : Mat) : Prop :=
    ∃ x y z : Mat, u=(x.plus y).plus z ∧ known f x ∧ known f y ∧ known f z

structure Seen (f : Mat) (p : Part) : Prop where
  pieces : p.fits f
  left : f.slot.base ≤ p.n f
  narrow : p.n f < 66 → within rGoal f.peak.id = true ∧ 9 ≤ f.b.z+p.b.1
  fixed : within rGoal f.peak.id ≠ true → p.n f = 66 → Boxed f (p.U f)
  records : acceptsRow rGoal (trimmed rShelf f.peak.id) (p.V f).id (p.B f).id (p.n f) = true
  rent : 144 ≤ 2*p.n f+(p.U f).d.t

variable {f : Mat} {p q r : Part}

theorem Seen.low (h : Seen f p) : leastWidth f ≤ p.n f := by
  unfold leastWidth
  split
  · exact h.left
  · exact Nat.le_of_not_gt fun d => by have := (h.narrow d).1; contradiction

theorem Seen.ticket (h : Seen f p) (m : f.tot=41)
    (e : p.n f + 2*leastWidth f ≤ f.rSum) : (p.see f).d ∈ tails f (leastWidth f) := by
  have c := p.serialize f
  have a := Part.count h.pieces m
  have d := h.low
  have z : acceptsRow rGoal (trimmed rShelf f.peak.id) (p.see f).v (p.see f).b
      (41+(p.l f).w+(p.r f).w)=true := by rw [c.1,c.2.1,← a]; exact h.records
  have l : p.l f ∈ duplex f.a f.b := duplex_mem h.pieces.1 h.pieces.2.1
  have t : p.r f ∈ duplex f.c f.d := duplex_mem h.pieces.2.2.1 h.pieces.2.2.2
  unfold tails
  refine List.mem_flatMap.mpr ⟨_,l,List.mem_filterMap.mpr ⟨_,t,?_⟩⟩
  dsimp only
  have b : (decide (leastWidth f ≤ 41+(p.l f).w+(p.r f).w) &&
      decide (41+(p.l f).w+(p.r f).w ≤ f.rSum-2*leastWidth f)) = true := by
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (by omega),decide_eq_true (by omega)⟩
  rw [ite_eq_left b]
  exact ite_eq_left z

theorem Seen.payment (h : Seen f p) :
    594 ≤ 9*p.n f + (66-f.slot.base)*(f.b.z+p.b.1) := by
  by_cases t : p.n f < 66
  · have a := Nat.mul_le_mul_left (66-f.slot.base) (h.narrow t).2
    have b := h.left
    omega
  omega

/-- Use the three choices of a residual axis, once each. -/
structure Shared (f : Mat) (p q r : Part) : Prop where
  rows0 : Seen f p
  rows1 : Seen f q
  rows2 : Seen f r
  mass : f.tot=41
  pool : f.pool=((p.U f).plus (q.U f)).plus (r.U f)
  width : f.rSum=p.n f+q.n f+r.n f
  mid : f.mid=(p.see f).d+(q.see f).d+(r.see f).d
  col : f.b.o=p.b.1+q.b.1+r.b.1

theorem Shared.price (t : Shared f p q r) :
    432 ≤ 2*f.rSum+f.pool.d.t := by
  rw [t.width,t.pool]
  simp only [Mat.plus,Col.plus]
  have := t.rows0.rent; have := t.rows1.rent; have := t.rows2.rent
  omega

theorem Shared.budget (t : Shared f p q r) : enough f=true := by
  have i := t.rows0.payment
  have j := t.rows1.payment
  have k := t.rows2.payment
  have e : 3*f.b.z+f.b.o=(f.b.z+p.b.1)+(f.b.z+q.b.1)+(f.b.z+r.b.1) := by
    have := t.col; omega
  unfold enough
  rw [Bool.or_eq_true,e,Nat.mul_add,Nat.mul_add,t.width]
  by_cases h : 198 ≤ p.n f+q.n f+r.n f
  · exact Or.inl (decide_eq_true h)
  exact Or.inr (decide_eq_true (by omega))

theorem Shared.total (t : Shared f p q r) : f.pool.tot=f.rSum := by
  rw [t.pool,Mat.plusTotal,Mat.plusTotal,t.width]
  rfl

theorem Shared.flat (t : Shared f p q r) (e : f.rSum=198) (d : within rGoal f.peak.id ≠ true) :
    Boxed f (p.U f) ∧ Boxed f (q.U f) ∧ Boxed f (r.U f) := by
  have one {i : Part} (a : Seen f i) : 66 ≤ i.n f :=
    Nat.le_of_not_gt (fun h => d (a.narrow h).1)
  have := one t.rows0; have := one t.rows1; have := one t.rows2
  have := t.width
  exact ⟨t.rows0.fixed d (by omega),t.rows1.fixed d (by omega),t.rows2.fixed d (by omega)⟩

end Ternary.Thorn
