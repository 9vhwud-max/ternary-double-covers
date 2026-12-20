import Ternary.FootApart

/-! The three physical box occurrences supporting a tight line. We
retain the list order, so a repeated occurrence is never silently merged. -/
namespace Ternary.Active.Refine.Foot
open Chart Lower SupportCode
variable {d : Nat} {L : List (Box d)} {x y : Window d} {i j : Fin d} {b : Box d}

def edge (s : Side) (u : Cut) := overlap u s % 2

def meets (i : Fin d) (x : Window d) (b : Box d) :=
  decide (allAt i (fun z => oddHit z b) x ≠ 0)

def carriers (L : List (Box d)) (i : Fin d) (x : Window d) := L.filter (meets i x)

/-- A line has three positive sites of mass two and a hole. -/
structure TightLine (L : List (Box d)) (i : Fin d) (x : Window d) : Prop where
  mass : ∀ u, count L (put x i u) = 0 ∨ count L (put x i u) = 2
  six : allAt i (count L) x = 6

private theorem side_sum (s : Side) : sum4 (edge s) = 2 := by
  cases s <;> rename_i a <;> revert a <;> decide

theorem in_line (p : meets i x b = true) (u : Cut) :
    oddHit (put x i u) b = edge (axis b i) u := by
  obtain ⟨t,ht⟩ := factor x b i
  have o : t%2=1 := by
    by_cases z : t%2=0
    · have n (v) : oddHit (put x i v) b = 0 := by
        rw [oddHit,ht,Nat.mul_mod,z,Nat.mul_zero]
      simp [meets,allAt,sum4,sum3,n] at p
    omega
  rw [oddHit,ht,Nat.mul_mod,o,Nat.mul_one,Nat.mod_mod]; rfl

private theorem off_line (p : meets i x b ≠ true) (u : Cut) : oddHit (put x i u) b = 0 := by
  obtain ⟨_,_,_,_,_,e⟩ := arrange (fun _ => 0) u
  unfold meets allAt at p
  rw [←e] at p
  simp only [decide_eq_true_eq,ne_eq] at p
  omega

theorem carried (m : b ∈ L) (p : oddHit (put x i u) b = 1) : b ∈ carriers L i x := by
  refine List.mem_filter.mpr ⟨m,?_⟩
  apply Classical.byContradiction; intro n
  have := off_line n u
  omega

theorem profile (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    count L (put x i u) = total (carriers L i x) (fun b => edge (axis b i) u) := by
  induction L with
  | nil => rfl
  | cons b t ih =>
    change oddHit _ b + count t _ = _
    by_cases p : meets i x b = true
    · rw [ih,in_line p]
      simp only [carriers,List.filter_cons,p,ite_true,total,List.map_cons,List.sum_cons]
    rw [ih,off_line p,Nat.zero_add]
    simp only [carriers,List.filter_cons,ite_eq_right p]

theorem carrier_sum (L : List (Box d)) (i : Fin d) (x : Window d) :
    allAt i (count L) x = 2 * (carriers L i x).length := by
  induction L with
  | nil => rfl
  | cons b t ih =>
    have e : allAt i (count (b::t)) x =
        allAt i (fun z => oddHit z b) x + allAt i (count t) x := by
      simp only [allAt,sum4,sum3,count,total,List.map_cons,List.sum_cons]; omega
    rw [e,ih]
    by_cases p : meets i x b = true
    · have z : allAt i (fun v => oddHit v b) x = 2 := by
        simpa only [allAt,sum4,sum3,in_line p] using side_sum (axis b i)
      simp only [carriers,List.filter_cons,p,ite_true,List.length_cons,z]; omega
    simp only [allAt,sum4,sum3,off_line p,carriers,List.filter_cons,ite_eq_right p,Nat.zero_add]

theorem TightLine.three (a : TightLine L i x) : (carriers L i x).length = 3 := by
  have := a.six; rw [carrier_sum] at this; omega

/-- A transverse section of a carrier always hits the base symbol. -/
theorem transverse (p : b ∈ carriers L i x) (ij : i ≠ j) :
    edge (axis b j) (axis x j) = 1 := by
  have n := (List.mem_filter.mp p).2
  obtain ⟨u,hu⟩ : ∃ u, oddHit (put x i u) b = 1 := by
    apply Classical.byContradiction; intro no
    have z (u) : oddHit (put x i u) b = 0 := by
      have e : oddHit (put x i u) b ≠ 1 := fun a => no ⟨u,a⟩
      unfold oddHit at *; omega
    simp [meets,allAt,sum4,sum3,z] at n
  have m := carried (i:=j) (x:=put x i u) (u:=axis (put x i u) j)
    (List.mem_filter.mp p).1 (by rw [put_back]; exact hu)
  have e := in_line (List.mem_filter.mp m).2 (axis (put x i u) j)
  rw [put_back,axis_put_other _ _ _ _ ij,hu] at e
  exact e.symm

private theorem ends_unique (s t : Side) (u v : Cut) (ne : u ≠ v)
    (su : edge s u = 1) (sv : edge s v = 1)
    (tu : edge t u = 1) (tv : edge t v = 1) : s = t := by
  cases u <;> cases v <;> try contradiction
  all_goals cases s <;> cases t <;> decide +revert +kernel

theorem same_axis (a : TightLine L i x) (e : carriers L i x = carriers L j y) : i = j := by
  by_cases ne : j = i
  · exact ne.symm
  have m (b) (p : b ∈ carriers L i x) : edge (axis b i) (axis y i) = 1 :=
    transverse (e ▸ p : b ∈ carriers L j y) ne
  have q := a.mass (axis y i)
  have eq : count L (put x i (axis y i)) = 3 := by
    rw [profile,←a.three]
    generalize carriers L i x = S at m ⊢
    induction S with
    | nil => rfl
    | cons b s ih =>
      simp only [total,List.map_cons,List.sum_cons,List.length_cons,m b List.mem_cons_self]
      have g := ih (fun c p => m c (List.mem_cons_of_mem _ p))
      unfold total at g
      omega
  omega

theorem same_hole (a : TightLine L i x) (z : count L x = 0) (v : count L y = 0)
    (e : carriers L i x = carriers L i y) : axis y i = axis x i := by
  have t : count L (put x i (axis y i)) = 0 := by
    rw [profile,e,←profile,put_back,v]
  have m := a.mass
  have s := a.six
  rw [allAt,sum4,sum3] at s
  have b := m none; have c := m (some 0); have d' := m (some 1); have f := m (some 2)
  have h : count L (put x i (axis x i)) = 0 := by rw [put_back,z]
  have cuts (u : Cut) : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by
    cases u with
    | none => simp
    | some q => simp; omega
  rcases cuts (axis x i) with l|l|l|l <;> rcases cuts (axis y i) with r|r|r|r <;>
    rw [l] at h <;> rw [r] at t <;> first | omega | exact r.trans l.symm

theorem same_transverse (p : b ∈ carriers L i x) {c : Box d} (q : c ∈ carriers L i x)
    (e : carriers L i x = carriers L i y) (ij : i ≠ j) (ne : axis b j ≠ axis c j) :
    axis y j = axis x j := by
  apply Classical.byContradiction; intro n
  exact ne (ends_unique _ _ _ _ n (transverse (e ▸ p : b ∈ carriers L i y) ij)
    (transverse p ij) (transverse (e ▸ q : c ∈ carriers L i y) ij) (transverse q ij))

private theorem coords (b : Box d) (x : Window d)
    (f : ∀ j, edge (axis b j) (axis x j) = 1) : oddHit x b = 1 := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have a : overlap x.1 b.1 % 2 = 1 := f 0
    have c : vol x.2 b.2 % 2 = 1 := ih b.2 x.2 (fun j => f j.succ)
    change overlap x.1 b.1 * vol x.2 b.2 % 2 = 1
    rw [Nat.mul_mod,a,c]

def looseness (i : Fin d) (b c t : Box d) (j : Fin d) :=
  if i ≠ j ∧ axis b j = axis c j ∧ axis b j = axis t j then 1 else 0

private theorem side_at (b : Box d) (i : Fin d) (s : Side) : axis (put b i s) i = s := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact ih b.2 j

private theorem side_off (b : Box d) (i j : Fin d) (s : Side) (h : i ≠ j) :
    axis (put b i s) j = axis b j := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases <;> cases j using Fin.cases
    · contradiction
    · rfl
    · rfl
    · exact ih b.2 _ _ (fun e => h (congrArg Fin.succ e))

/-- Capacity of one specified triple. The hypotheses concern only selected
holes. No parity outside the selected lines, and no double cover, is used. -/
theorem triple_cap (a : TightLine L i x) (z : count L x = 0)
    {c t : Box d} (e : carriers L i x = [b,c,t])
    (G : Window d → Nat) (bin : ∀ y, G y ≤ 1)
    (sub : ∀ y, G y ≠ 0 → count L y = 0 ∧ carriers L i y = [b,c,t]) :
    census 1 1 G ≤ 2^sumI (looseness i b c t) := by
  have fix (y) (p : G y ≠ 0) (j) (v : looseness i b c t j = 0) : axis y j = axis x j := by
    obtain ⟨m,n⟩ := sub y p
    have f := e.trans n.symm
    by_cases ij : i=j
    · subst j; exact same_hole a z m f
    have h : b ∈ carriers L i x := by simp [e]
    by_cases bc : axis b j = axis c j
    · have bt : axis b j ≠ axis t j := by simpa [looseness,ij,bc] using v
      exact same_transverse h (c:=t) (by simp [e]) f ij bt
    exact same_transverse h (c:=c) (by simp [e]) f ij bc
  let s := Side.one ((axis x i).getD 0)
  apply fibre (put b i s) G _ (looseness i b c t) x fix
  intro y
  by_cases p : G y = 0
  · omega
  apply Nat.le_trans (bin y)
  apply Nat.le_of_eq; symm
  apply coords
  intro j
  by_cases ij : i=j
  · subst j
    rw [side_at,fix y p i (by simp [looseness])]
    unfold s
    cases axis x i <;> simp [edge,overlap,Side.hit]
  rw [side_off _ _ _ _ ij]
  exact transverse (i:=i) (L:=L) (by simp [(sub y p).2]) ij

private theorem parity_forces (s t : Side) : ¬ ∀ u, (2*edge s u + edge t u)%2 = 0 := by
  intro h
  have z (u) : edge t u = 0 := by
    have m := h u
    unfold edge at *
    omega
  have p := side_sum t
  simp [sum4,sum3,z] at p

theorem TightLine.sides (a : TightLine L i x) {c t : Box d} (e : carriers L i x = [b,c,t]) :
    axis b i ≠ axis c i ∧ axis b i ≠ axis t i ∧ axis c i ≠ axis t i := by
  have f (u) : (edge (axis b i) u + (edge (axis c i) u + edge (axis t i) u)) % 2 = 0 := by
    have m := a.mass u
    rw [profile,e] at m
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at m
    omega
  refine ⟨fun h => parity_forces (axis c i) (axis t i) ?_,
    fun h => parity_forces (axis t i) (axis c i) ?_,
    fun h => parity_forces (axis t i) (axis b i) ?_⟩ <;>
    intro u <;> have g := f u <;> rw [h] at g <;> omega

end Ternary.Active.Refine.Foot
