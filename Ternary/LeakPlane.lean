import Ternary.CrossJoint

/-! A local alternative to a quiet cut. Two selected lines are compatible
when selection persists across their arms and the carry has zero mixed
difference on their plane. Arrows are allowed, even on that plane. -/
namespace Ternary.Active.Refine.Cascade.Leak
open Lower Chart Outer
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop} {i j : Fin d} {x : Window d}

def Rectangle (L : List (Box d)) (i j : Fin d) (x : Window d) :=
  ∀ u v : Cut, (carry L (put (put x i u) j v) + carry L x) % 2 =
      (carry L (put x i u) + carry L (put x j v)) % 2

structure Compatible (L : List (Box d)) (A B : Fin d → Prop) (i j : Fin d) (x : Window d) : Prop where
  along_i : ∀ u, First L B j (put x i u)
  along_j : ∀ v, First L A i (put x j v)
  mixed : Rectangle L i j x

/-- Sufficient bit test on just one plane, with no assertion away from it. -/
def QuietHere (L : List (Box d)) (A : Fin d → Prop) (i j : Fin d) (x : Window d) :=
  (∀ u v k, A k →
    field L k (put (put x i u) j v) % 2 = field L k (put x i u) % 2) ∧
  (∀ u v k, ¬ A k →
    field L k (put (put x j v) i u) % 2 = field L k (put x j v) % 2)

private theorem slide (p : First L A i x) (v : Cut)
    (fixed : ∀ k, A k → field L k (put x j v) % 2 = field L k x % 2) :
    First L A i (put x j v) :=
  ⟨p.1,(fixed i p.1).trans p.2.1,fun k m q => p.2.2 k m ((fixed k m).symm.trans q)⟩

private theorem mark_fixed (x : Window d) (ne : i ≠ j) (v : Cut)
    (fixed : field L j (put x i v) % 2 = field L j x % 2) :
    term L (put x i v) j % 2 = term L x j % 2 := by
  unfold term; rw [axis_put_other _ _ _ _ ne]; split
  · exact fixed
  rfl

theorem of_quiet_here (sub : ∀ j, B j → ¬A j) (p : First L A i x) (q : First L B j x)
    (test : QuietHere L A i j x) : Compatible L A B i j x := by
  have jb := sub _ q.1
  have ij : i ≠ j := fun e => jb (e ▸ p.1)
  have a (v k) (m : A k) : field L k (put x j v) % 2 = field L k x % 2 := by
    simpa only [put_back] using test.1 (axis x i) v k m
  have b (u k) (m : ¬A k) : field L k (put x i u) % 2 = field L k x % 2 := by
    simpa only [put_back] using test.2 u (axis x j) k m
  refine ⟨fun u => slide q u (fun k m => b u k (sub k m)),fun v => slide p v (a v),?_⟩
  intro u v
  have z (k) :
      (term L (put (put x i u) j v) k + term L x k) % 2 =
        (term L (put x i u) k + term L (put x j v) k) % 2 := by
    by_cases ka : A k
    · have ne : j ≠ k := fun e => jb (e.symm ▸ ka)
      have := mark_fixed _ ne _ (test.1 u v k ka)
      have := mark_fixed _ ne _ (a v k ka)
      omega
    have ne : i ≠ k := fun e => ka (e ▸ p.1)
    have := mark_fixed _ ne _ (test.2 u v k ka)
    have := mark_fixed _ ne _ (b u k ka)
    rw [put_comm _ i j u v ij]; omega
  have := mod_sum z
  rw [sumI_add,sumI_add] at this
  unfold carry; omega

theorem of_quiet_cut (safe : QuietCut L A) (sub : ∀ j, B j → ¬A j)
    (p : First L A i x) (q : First L B j x) : Compatible L A B i j x := by
  apply of_quiet_here sub p q
  constructor
  · intro u v k m
    have q' := first_other q p.2.1 (fun k b => (safe _ _ p.1 (sub _ b)).1) u
    exact Classical.byContradiction fun no => (safe _ _ m (sub _ q.1)).2 ⟨_,_,q'.2.1,no⟩
  intro u v k m
  have p' := first_other p q.2.1 (fun k a => (safe _ _ a (sub _ q.1)).2) v
  exact Classical.byContradiction fun no => (safe _ _ p.1 m).1 ⟨_,_,p'.2.1,no⟩

private theorem off_two (h : Double L) (ii : field L i x % 2 = 1) (z : count L x = 0)
    (light : ∀ u, count L (put x i u) ≤ 2) {u} (hu : u ≠ axis x i) :
    count L (put x i u) = 2 := by
  have t := odd_line_mass h x i ii
  have q := light none; have := light (some 0); have := light (some 1); have := light (some 2)
  have back : count L (put x i (axis x i)) = 0 := by rw [put_back,z]
  have choices (v : Cut) : v = none ∨ v = some 0 ∨ v = some 1 ∨ v = some 2 := by
    cases v with
    | none => exact .inl rfl
    | some v => simp; omega
  simp only [allAt,sum4,sum3] at t
  rcases choices (axis x i) with e|e|e|e <;> rw [e] at back hu <;>
    rcases choices u with rfl|rfl|rfl|rfl <;> (first | contradiction | omega)

theorem cross_mod (h : Double L)
    (rect : Rectangle L i j x) (p : Clean L i j x)
    {u v : Cut} (hu : u ≠ axis x i) (hv : v ≠ axis x j) :
    count L (put (put x i u) j v) % 4 = 0 := by
  have := rect u v
  have eq (c) : count L c % 4 + 2*carry L c = 2 := carry_formula h c
  have o := eq x
  have xi := eq (put x i u)
  have xj := eq (put x j v)
  have := eq (put (put x i u) j v)
  rw [p.1] at o
  rw [off_two h p.2.1 p.1 p.2.2.2.1 hu] at xi
  rw [off_two h p.2.2.1 p.1 p.2.2.2.2 hv] at xj
  omega

private theorem others (a : Cut) :
    ∃ b c v, b ≠ a ∧ c ≠ a ∧ v ≠ a ∧ ∀ g : Cut → Nat, g a + (g b + g c + g v) = sum4 g := by
  obtain ⟨b,c,v,_,_,e⟩ := arrange (fun _ => 0) a
  have nodup := Refine.unique e
  simp only [List.nodup_cons,List.mem_cons,not_or] at nodup
  exact ⟨b,c,v,Ne.symm nodup.1.1,Ne.symm nodup.1.2.1,Ne.symm nodup.1.2.2.1,e⟩

theorem cross_row (h : Double L)
    (ij : i ≠ j) (rect : Rectangle L i j x) (p : Clean L i j x) {u : Cut} (hu : u ≠ axis x i) :
    2 ≤ allAt j (high L) (put x i u) := by
  obtain ⟨b,c,v,eb,ec,ev,e⟩ := others (axis x j)
  let y := put x i u
  have f : put y j (axis x j) = y := by
    unfold y; rw [put_comm _ i j u _ ij,put_back]
  have front : count L y = 2 := off_two h p.2.1 p.1 p.2.2.2.1 hu
  have bound (v) := (on_line h j y v).1
  simp only [allAt,←e,f,front] at bound
  have head := bound (axis x j)
  rw [f,front] at head
  have bb := bound b; have cc := bound c; have vv := bound v
  have marks (v) (ne : v ≠ axis x j) :
      count L (put y j v) = 0 ∨ 4 ≤ count L (put y j v) ∧ high L (put y j v) = 1 := by
    have q : count L (put y j v) % 4 = 0 := cross_mod h rect p hu ne
    unfold high; split <;> omega
  have mb := marks b eb
  have mc := marks c ec
  have mv := marks v ev
  change 2 ≤ allAt j (high L) y
  rw [allAt,←e]; omega

theorem cross_unique (h : Double L)
    (ij : i ≠ j) (rect : Rectangle L i j x) (p : Clean L i j x)
    {u v : Cut} (q : Clean L i j (put (put x i u) j v)) :
    u = axis x i ∧ v = axis x j := by
  by_cases hu : u = axis x i
  · rw [hu,put_back] at q
    refine ⟨hu,?_⟩
    by_cases hv : v = axis x j
    · exact hv
    have := off_two h p.2.2.1 p.1 p.2.2.2.2 hv
    have := q.1; omega
  have zero (w) : high L (put (put x i u) j w) = 0 := by
    have a := q.2.2.2.2 w
    rw [put_twice] at a
    unfold high; split <;> omega
  have t := cross_row h ij rect p hu
  simp [allAt,sum4,sum3,zero] at t

theorem cross_high (h : Double L)
    (ij : i ≠ j) (rect : Rectangle L i j x) (p : Clean L i j x) :
    6 ≤ allAt i (allAt j (high L)) x := by
  obtain ⟨b,c,v,eb,ec,ev,e⟩ := others (axis x i)
  have := cross_row h ij rect p eb
  have := cross_row h ij rect p ec
  have := cross_row h ij rect p ev
  rw [allAt,←e]; omega

end Ternary.Active.Refine.Cascade.Leak
