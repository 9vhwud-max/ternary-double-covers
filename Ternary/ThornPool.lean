import Ternary.ThornStamp

/-! Averaging and fixed-volume conditions on the nine actual rows. -/
namespace Ternary.Thorn
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

theorem sides (a b c : Nat) :
    (3*a ≤ a+b+c ∨ 3*b ≤ a+b+c ∨ 3*c ≤ a+b+c) ∧
      (a+b+c ≤ 3*a ∨ a+b+c ≤ 3*b ∨ a+b+c ≤ 3*c) := by omega

variable {f u : Mat} {p q r : Part}

def fees (f : Mat) := tags.filter fun t => within t.1 f.peak.id
def ledger (f : Mat) := sums f.weight (fees f)

theorem Boxed.entry (h : Boxed f u) (w : u.weight=f.weight) :
    u.a.o ∈ ledger f := by
  obtain ⟨x,y,z,rfl,a,b,c⟩ := h
  rw [Mat.plusWeight,Mat.plusWeight] at w
  refine List.mem_flatMap.mpr ⟨_,a.2,List.mem_flatMap.mpr
    ⟨_,b.2,List.mem_filterMap.mpr ⟨_,c.2,?_⟩⟩⟩
  dsimp only
  rw [show f.weight-x.weight-y.weight=z.weight by omega]
  simp [Mat.plus,Col.plus]

theorem Shared.stencil_ok (t : Shared f p q r) : stencil f=true := by
  unfold stencil
  rw [Bool.or_eq_true,Bool.or_eq_true]
  by_cases b : 201 ≤ f.rSum
  · exact Or.inl (Or.inl (decide_eq_true b))
  by_cases d : within rGoal f.peak.id = true
  · exact Or.inl (Or.inr d)
  right
  have one {i : Part} (a : Seen f i) : 66 ≤ i.n f :=
    Nat.le_of_not_gt (fun h => d (a.narrow h).1)
  have record {i : Part} (a : Seen f i) (e : i.n f=66) :
      (i.U f).a.o ∈ ledger f :=
    (a.fixed d e).entry (Part.incidence a.pieces)
  have z : (ledger f).isEmpty = false := by
    have y : ∃ v, v ∈ ledger f := by
      have := one t.rows0; have := one t.rows1; have := one t.rows2
      have := t.width
      rcases (show p.n f=66 ∨ q.n f=66 ∨ r.n f=66 by omega) with h|h|h
      · exact ⟨_,record t.rows0 h⟩
      · exact ⟨_,record t.rows1 h⟩
      · exact ⟨_,record t.rows2 h⟩
    cases g : ledger f with
    | nil => simp [g] at y
    | cons => rfl
  dsimp only
  rw [Bool.and_eq_true,Bool.or_eq_true]
  refine ⟨by change (!(ledger f).isEmpty)=true; rw [z]; rfl,?_⟩
  by_cases e : f.rSum=198
  · right
    obtain ⟨i,j,k⟩ := t.flat e d
    have a := i.entry (Part.incidence t.rows0.pieces)
    have b := j.entry (Part.incidence t.rows1.pieces)
    have c := k.entry (Part.incidence t.rows2.pieces)
    rw [Bool.and_eq_true,t.pool]
    obtain ⟨h,g⟩ := sides (p.U f).a.o (q.U f).a.o (r.U f).a.o
    constructor
    · apply List.any_eq_true.mpr
      rcases h with l|l|l
      · exact ⟨_,a,decide_eq_true l⟩
      · exact ⟨_,b,decide_eq_true l⟩
      · exact ⟨_,c,decide_eq_true l⟩
    · apply List.any_eq_true.mpr
      rcases g with l|l|l
      · exact ⟨_,a,decide_eq_true l⟩
      · exact ⟨_,b,decide_eq_true l⟩
      · exact ⟨_,c,decide_eq_true l⟩
  exact Or.inl (by simp [e])

def Paid (f u : Mat) (k : Nat) : Prop :=
   (∃ x, known f x ∧ 3*digit k x ≤ digit k u) ∧
   (∃ x, known f x ∧ digit k u ≤ 3*digit k x)

theorem Boxed.bounds (h : Boxed f u) (m : u.tot < 256) {k : Nat} (a : k ∈ lanes) : Paid f u k := by
  obtain ⟨x,y,z,rfl,b,c,d⟩ := h
  have p : (x.plus y).tot < 256 := by rw [Mat.plusTotal] at m; omega
  unfold Paid
  rw [money a m,money a p]
  obtain ⟨i,j⟩ := sides (digit k x) (digit k y) (digit k z)
  constructor
  · rcases i with t|t|t
    · exact ⟨_,b,t⟩
    · exact ⟨_,c,t⟩
    · exact ⟨_,d,t⟩
  · rcases j with t|t|t
    · exact ⟨_,b,t⟩
    · exact ⟨_,c,t⟩
    · exact ⟨_,d,t⟩

theorem Shared.average (t : Shared f p q r) (e : f.rSum=198)
    (d : within rGoal f.peak.id ≠ true) {k} (a : k ∈ lanes) :
    between f.pool.id (trimmed rShelf f.peak.id) k = true := by
  obtain ⟨i,j,l⟩ := t.flat e d
  have w := t.total.trans e
  rw [t.pool] at w
  have h : digit k f.pool = digit k (p.U f)+digit k (q.U f)+digit k (r.U f) := by
    rw [t.pool,money a (by omega),money a (by rw [Mat.plusTotal] at w; omega)]
  rw [Mat.plusTotal,Mat.plusTotal] at w
  obtain ⟨⟨x,u,b⟩,⟨y,v,c⟩⟩ := i.bounds (by omega) a
  obtain ⟨⟨x',u',b'⟩,⟨y',v',c'⟩⟩ := j.bounds (by omega) a
  obtain ⟨⟨x'',u'',b''⟩,⟨y'',v'',c''⟩⟩ := l.bounds (by omega) a
  unfold between
  rw [Bool.and_eq_true]
  constructor
  · apply List.any_eq_true.mpr
    have low : 9*digit k x ≤ digit k f.pool ∨ 9*digit k x' ≤ digit k f.pool ∨
        9*digit k x'' ≤ digit k f.pool := by omega
    rcases low with s|s|s
    · exact ⟨_,u.1,decide_eq_true s⟩
    · exact ⟨_,u'.1,decide_eq_true s⟩
    · exact ⟨_,u''.1,decide_eq_true s⟩
  · apply List.any_eq_true.mpr
    have high : digit k f.pool ≤ 9*digit k y ∨ digit k f.pool ≤ 9*digit k y' ∨
        digit k f.pool ≤ 9*digit k y'' := by omega
    rcases high with s|s|s
    · exact ⟨_,v.1,decide_eq_true s⟩
    · exact ⟨_,v'.1,decide_eq_true s⟩
    · exact ⟨_,v''.1,decide_eq_true s⟩

theorem Shared.pooled_ok (t : Shared f p q r) : pooled f=true := by
  unfold pooled
  rw [Bool.or_eq_true,Bool.or_eq_true]
  by_cases e : f.rSum=198
  · by_cases d : within rGoal f.peak.id = true
    · exact Or.inl (Or.inr d)
    exact Or.inr (List.all_eq_true.mpr (fun _ a => t.average e d a))
  exact Or.inl (Or.inl (by simp [e]))

theorem Shared.compat (t : Shared f p q r) : compatible f=true := by
  have i := t.rows0.low; have j := t.rows1.low; have k := t.rows2.low
  have := t.width
  have a := t.rows0.ticket t.mass (by omega)
  have b := t.rows1.ticket t.mass (by omega)
  have c := t.rows2.ticket t.mass (by omega)
  simp only [compatible,t.budget,t.pooled_ok,t.stencil_ok,Bool.and_true,Bool.and_eq_true]
  refine ⟨decide_eq_true (by omega),List.any_eq_true.mpr ⟨_,a,List.any_eq_true.mpr ⟨_,b,?_⟩⟩⟩
  rw [show f.mid-(p.see f).d-(q.see f).d = (r.see f).d by have := t.mid; omega]
  exact List.contains_iff_mem.mpr c

end Ternary.Thorn
