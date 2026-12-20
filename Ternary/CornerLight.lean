import Ternary.Corner

/-!
# A light crossing with mixed holes

Only one pure row is required. A transverse column through its hole
is forced to vanish, and each of the two off-triangle holes on that
column needs a third starred active axis.
-/
namespace Ternary.Active.Refine.Corner
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {g : Grid i j}
  {x y z a b r : Fin 3} {V W : Cut}

/-- Every mass on the plane is zero or two. -/
def Light (L : List (Box d)) (g : Grid i j) :=
  ∀ u v, count L (g.cell u v) ≤ 2

private theorem light_even (h : Double L) (l : Light L g) (u v : Cut) :
    count L (g.cell u v) = 0 ∨ count L (g.cell u v) = 2 := by
  have e := (on_line h i (g.cell u v) u).2
  rw [g.row] at e
  have := l u v
  omega

private theorem endpoints (h : Double L) (l : Light L g)
    (ord : ∀ f : Cut → Nat, sum4 f = f V + f W + f (some a) + f (some b))
    (u : pure L i (g.cell none (some a)))
    (hy : count L (g.cell (some y) W) = 0) (iy : intense L j (g.cell (some y) W)) :
    count L (g.cell (some y) V) = 2 ∧ count L (g.cell (some y) (some b)) = 2 := by

  have p := pos_of_pure u y
  rw [g.row] at p
  have q := odd_line_mass h (g.cell (some y) W) j iy.1.1.1
  simp only [allAt,g.col,ord] at q
  have := l (some y) V
  have := l (some y) (some b)
  omega

/-- Two simultaneous hits at the outside position would require two
identical edges of a triangle. The argument counts box occurrences. -/
private theorem blocked (h : Double L) (l : Light L g) (t : Triple x y z)
    (ord : ∀ f : Cut → Nat, sum4 f = f V + f W + f (some a) + f (some b))
    (u : pure L i (g.cell none (some a)))
    (hx : count L (g.cell (some x) V) = 0) (hy : count L (g.cell (some y) W) = 0)
    (ix : intense L j (g.cell (some x) V)) (iy : intense L j (g.cell (some y) W)) :
    count L (g.cell none V) = 0 := by
  rcases light_even h l none V with e|e
  · exact e
  obtain ⟨yv,yb⟩ := endpoints h l ord u hy iy
  have ya := pos_of_pure u y
  rw [g.row] at ya
  have m := line_mod h (g.cell none V) i
  simp only [allAt,g.row,reorder t,muted h u ix hx] at m
  have hz : count L (g.cell (some z) V) = 0 := by
    have := l (some z) V; omega
  have per (B : Box d) (mem : B ∈ L) :
      2 * oddHit (g.cell none V) B + oddHit (g.cell (some y) (some a)) B ≤
      oddHit (g.cell (some y) V) B + oddHit (g.cell (some y) (some b)) B := by
    have row := odd_parity (g.cell none V) B i
    have col := odd_parity (g.cell (some y) none) B j
    simp only [allAt,g.row,reorder t,absent mem hx,absent mem hz] at row
    simp only [allAt,g.col,ord,absent mem hy] at col
    by_cases hit : oddHit (g.cell none V) B = 1
    · have cross : oddHit (g.cell (some y) V) B = 1 := by
        unfold oddHit at row hit ⊢; omega
      have atA := paired_cols hit cross (some a)
      rw [absent mem u.1.2.1] at atA
      unfold oddHit at *
      omega
    unfold oddHit at *
    omega
  have contra := total_le L _ _ per
  rw [total_plus,total_scale,total_plus] at contra
  unfold count at ya yb yv e
  omega

/-- A mixed pair of intense columns forces an entirely blank column
through the original pure hole. -/
theorem blank_column (h : Double L) (l : Light L g) (t : Triple x y z) (s : Triple a b r)
    (u : pure L i (g.cell none (some a)))
    (hx : count L (g.cell (some x) none) = 0)
    (hy : count L (g.cell (some y) (some r)) = 0)
    (ix : intense L j (g.cell (some x) none))
    (iy : intense L j (g.cell (some y) (some r))) :
    ∀ v, count L (g.cell none v) = 0 := by
  have ns := blocked h l t (V:=none) (W:=some r) (b:=b)
    (fun f => by rw [reorder s]; omega) u hx hy ix iy
  have t' : Triple y x z := ⟨Ne.symm t.1,t.2.2,t.2.1⟩
  have nr := blocked h l t' (V:=some r) (W:=none) (b:=b)
    (fun f => by rw [reorder s]; omega) u hy hx iy ix
  have na := u.1.2.1
  have nb := (on_line h j (g.cell none none) (some b)).1
  simp only [allAt,g.col,reorder s] at nb
  have all : allAt j (count L) (g.cell none none) = 0 := by
    simp only [allAt,g.col,reorder s]; omega
  intro v
  have hb := (on_line h j (g.cell none none) v).1
  rw [g.col,all] at hb
  omega

private theorem third (h : Double L) {p : Window d} (z : count L p = 0)
    (si : field L i p % 2 = 0) (sj : field L j p % 2 = 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ axis p k = none ∧ field L k p % 2 = 1 := by
  apply Classical.byContradiction
  intro no
  have row (k : Fin d) : term L p k % 2 = (0:Nat)%2 := by
    unfold term
    split
    · next a =>
      by_cases e : k=i
      · subst k; exact si
      by_cases f : k=j
      · subst k; exact sj
      have : field L k p % 2 ≠ 1 := fun o => no ⟨k,e,f,a,o⟩
      omega
    rfl
  have m := mod_sum (g:=fun _ => 0) row
  rw [sumI_zero] at m
  have e : count L p % 4 + 2 * (sumI (term L p) % 2) = 2 := carry_formula h p
  omega

/-- Each off-triangle zero at the star column requires an odd starred
axis other than the two displayed axes. Thus the configuration is
impossible on a plane fixing all other coordinates to letters. -/
theorem hidden_axis (h : Double L) (l : Light L g) (t : Triple x y z) (s : Triple a b r)
    (u : pure L i (g.cell none (some a)))
    (hx : count L (g.cell (some x) none) = 0)
    (hy : count L (g.cell (some y) (some r)) = 0)
    (ix : intense L j (g.cell (some x) none))
    (iy : intense L j (g.cell (some y) (some r)))
    (v : Cut) (off : v = none ∨ v = some r) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ axis (g.cell none v) k = none ∧
      field L k (g.cell none v) % 2 = 1 := by
  apply third h (blank_column h l t s u hx hy ix iy v) (i:=i) (j:=j)
  · rcases off with rfl|rfl
    · exact muted h u ix hx
    exact muted h u iy hy
  have e := field_self L (g.cell none (some a)) j v
  rw [g.col] at e
  have ne : field L j (g.cell none (some a)) % 2 ≠ 1 :=
    fun eq => g.apart (u.2.2 j eq).symm
  omega


/-- With no entry above two the entire table is forced. -/
theorem light_table (h : Double L) (l : Light L g) (t : Triple x y z) (s : Triple a b r)
    (u : pure L i (g.cell none (some a)))
    (hx : count L (g.cell (some x) none) = 0)
    (hy : count L (g.cell (some y) (some r)) = 0)
    (ix : intense L j (g.cell (some x) none))
    (iy : intense L j (g.cell (some y) (some r))) :
    (∀ v, count L (g.cell none v) = 0) ∧
    (∀ p : Fin 3, count L (g.cell (some p) (some a)) = 2 ∧
      count L (g.cell (some p) (some b)) = 2) ∧
    count L (g.cell (some x) (some r)) = 2 ∧ count L (g.cell (some y) none) = 2 ∧
    count L (g.cell (some z) (some r)) = 2 ∧ count L (g.cell (some z) none) = 2 ∧
    serves L i (g.cell none (some b)) := by
  have blank := blank_column h l t s u hx hy ix iy
  have off := muted h u ix hx
  have off' := muted h u iy hy
  have on : field L i (g.cell none (some b)) % 2 = 1 := by
    have e := field_line L (g.cell none none) i j g.apart
    simp only [g.col] at e
    have p := reorder s (fun v => field L i (g.cell none v))
    simp only [sum4] at p
    have q := u.1.1.1.1
    omega
  obtain ⟨xr,xb⟩ := endpoints h l (V:=some r) (W:=none) (b:=b)
    (fun f => by rw [reorder s]; omega) u hx ix
  obtain ⟨ys,yb⟩ := endpoints h l (V:=none) (W:=some r) (b:=b)
    (fun f => by rw [reorder s]; omega) u hy iy
  have zr : count L (g.cell (some z) (some r)) = 2 := by
    have e := line_mod h (g.cell none (some r)) i
    simp only [allAt,g.row,reorder t,blank,off',xr,hy] at e
    have := l (some z) (some r)
    omega
  have zs : count L (g.cell (some z) none) = 2 := by
    have e := line_mod h (g.cell none none) i
    simp only [allAt,g.row,reorder t,blank,off,hx,ys] at e
    have := l (some z) none
    omega
  refine ⟨blank,?_,xr,ys,zr,zs,?_⟩
  · intro p
    constructor
    · have e := pos_of_pure u p
      rw [g.row] at e
      exact e
    have zb : count L (g.cell (some z) (some b)) = 2 := by
      have e := line_mod h (g.cell none (some b)) i
      simp only [allAt,g.row,reorder t,blank,on,xb,yb] at e
      have := l (some z) (some b)
      omega
    unfold Triple at t
    rcases (by omega : p=x ∨ p=y ∨ p=z) with rfl|rfl|rfl <;> assumption
  · have ri := keep u.1.1 (some x)
    have rj := keep ix.1 (some a)
    have bj := keep ix.1 (some b)
    rw [g.row] at ri
    rw [g.col] at rj bj
    have eq := Nat.le_antisymm (ri.1.2 j rj.1.1) (rj.1.2 i ri.1.1)
    have bi : serves L i (g.cell (some x) (some b)) := by
      have q := field_self L (g.cell none (some b)) i (some x)
      rw [g.row] at q
      exact ⟨⟨by rw [q,on],fun k hk => by rw [eq]; exact bj.1.2 k hk⟩,none,
        by rw [g.row,blank]⟩
    have e := keep bi none
    rw [g.row] at e
    exact e

end Ternary.Active.Refine.Corner
