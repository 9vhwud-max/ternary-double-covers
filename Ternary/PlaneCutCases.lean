import Ternary.PlaneCutLight

/-!
# Five local mass tables, including the shared-hole alternative

With two meeting intense lines placed first the fourth crossing is
either positive (a triangle frame) or a common hole on the two new
productive lines. In the latter case a rectangle obstruction, not
line parity alone, rules out a spurious sixth table.
-/
namespace Ternary.Active.Refine.PlaneCut
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {g : Grid i j}
  {x y z t a b v w : Cut}

private theorem small (h : Double L) (l : Light L g) (x a : Cut) :
    N L g x a = 0 ∨ N L g x a = 2 := by
  have e := (on_line h i (g.cell x a) x).2
  rw [g.row] at e
  have := l x a
  unfold N; omega

/-- The outside diagonal in the sparse shared-hole table cannot
be filled by a rectangle avoiding the other holes. -/
theorem isolated (o : Order x y z t) (s : Order a b v w)
    (ta : N L g t a = 0) (xw : N L g x w = 0) (yb : N L g y b = 0)
    (tv : N L g t v = 0) (zw : N L g z w = 0) : N L g t w = 0 := by
  have nil (B : Box d) (m : B ∈ L) : H g t w B = 0 := by
    have e := span g o w B
    have f := upright g s t B
    have := zero m ta
    have := zero m xw
    have := zero m yb
    have := zero m tv
    have := zero m zw
    have := bit g t w B
    by_cases on : H g t w B = 1
    · have r : H g y w B = 1 := by omega
      have c : H g t b B = 1 := by omega
      have eq := agree r on b
      omega
    omega
  have e := total_eq nil
  rw [total_const,Nat.zero_mul] at e
  exact e

/-- Fix the names of the two unused labels on each axis by putting
the hole last on each of the two original lines. -/
structure Named (L : List (Box d)) (g : Grid i j) (x y z t a b v w : Cut) : Prop
    extends Strip L g x y z t a b v w where
  za : N L g z a = 2
  ta : N L g t a = 0
  xv : N L g x v = 2
  xw : N L g x w = 0

theorem named (h : Double L) (l : Light L g)
    (si : intense L i (g.cell x a)) (sj : intense L j (g.cell x a)) :
    ∃ y z t b v w, Named L g x y z t a b v w := by
  obtain ⟨y,z,t,b,v,w,p⟩ := extract h l si sj
  have top := p.row.top
  have left : sum4 (fun r => N L g x r) = 6 := p.col.top
  rw [p.col.ver] at top
  rw [p.row.ver] at left
  have xa := p.row.meets
  have ya : N L g y a = 2 := p.col.again
  have xb := p.row.again
  have ha : Split (N L g z a) (N L g t a) := by
    have := small h l z a
    unfold Split; omega
  have hx : Split (N L g x v) (N L g x w) := by
    have := small h l x v
    unfold Split; omega
  rcases ha with e|e <;> rcases hx with f|f
  · exact ⟨y,t,z,b,w,v,p.flip.turn,e.2,e.1,f.2,f.1⟩
  · exact ⟨y,t,z,b,v,w,p.flip,e.2,e.1,f.1,f.2⟩
  · exact ⟨y,z,t,b,w,v,p.turn,e.1,e.2,f.2,f.1⟩
  · exact ⟨y,z,t,b,v,w,p,e.1,e.2,f.1,f.2⟩

/-- The nine entries not already specified by the two crossing
lines. The five alternatives are ordered by the fourth intersection
and the two relative hole positions. -/
def shapes (yb zb tb yv yw zv tv zw tw : Nat) :=
  (yb = 0 ∧ zb = 2 ∧ tb = 2 ∧ yv = 2 ∧ yw = 2 ∧ zv = 2 ∧ tv = 2 ∧ zw = 2 ∧ tw = 0) ∨
  (yb = 2 ∧ zb = 0 ∧ tb = 2 ∧ yv = 2 ∧ yw = 0 ∧ zv = 2 ∧ tv = 2 ∧ zw = 0 ∧ tw = 0) ∨
  (yb = 2 ∧ zb = 2 ∧ tb = 0 ∧ yv = 0 ∧ yw = 2 ∧ zv = 2 ∧ tv = 0 ∧ zw = 2 ∧ tw = 0) ∨
  (yb = 2 ∧ zb = 2 ∧ tb = 0 ∧ yv = 2 ∧ yw = 0 ∧ zv = tv ∧ tv = zw ∧ zw = tw ∧ (tw=0 ∨ tw=2))

private theorem both_pos (p : Named L g x y z t a b v w)
    (f : Frame L g x y z t a b v w) (h : Double L) (l : Light L g) :
    shapes (N L g y b) (N L g z b) (N L g t b) (N L g y v) (N L g y w)
      (N L g z v) (N L g t v) (N L g z w) (N L g t w) := by
  have aligned : N L g z b = 2 ∨ N L g y v = 2 := by
    by_cases e : N L g z b = 2
    · exact .inl e
    right
    apply Classical.byContradiction
    intro ne
    have skew : Skew L g x y z t a b v w := ⟨f,by rw [p.za]; exact Ne.symm e,
      by rw [p.xv]; exact Ne.symm ne⟩
    have := (skew.row h v).1
    have := p.row.low
    omega
  have zv := small h l z v
  have hb := f.hb; have vy := f.vy
  have e := block f
  simp only [p.za,p.xv] at e
  have yb := f.yb
  rcases hb with ⟨zb,tb⟩|⟨zb,tb⟩ <;> rcases vy with ⟨yv,yw⟩|⟨yv,yw⟩ <;>
    rw [zb,yv] at e <;> simp only [Nat.reduceDiv,Nat.reduceAdd,Nat.reduceSub,Nat.add_zero,
        Nat.mul_zero,Nat.mul_one] at e
  · omega
  · have := forced f (by rw [p.za,zb]; decide)
    exact .inr (.inl ⟨yb,zb,tb,yv,yw,by omega,by omega,by omega,by omega⟩)
  · have ne : N L g x v ≠ N L g y v := by rw [p.xv,yv]; decide
    have force : F L g x a y b = 1 := by have h := forced f.swap ne; exact h
    exact .inr (.inr (.inl ⟨yb,zb,tb,yv,yw,by omega,by omega,by omega,by omega⟩))
  · exact .inr (.inr (.inr ⟨yb,zb,tb,yv,yw,by omega,by omega,by omega,by omega⟩))


private theorem common (p : Named L g x y z t a b v w) (h : Double L) (l : Light L g)
    (yb : N L g y b = 0) (zb : N L g z b = 2) (tb : N L g t b = 2)
    (yv : N L g y v = 2) (yw : N L g y w = 2) :
    N L g z v = 2 ∧ N L g t v = 2 ∧ N L g z w = 2 ∧ N L g t w = 0 := by
  have rv := line_mod h (g.cell x v) i
  have rw' := line_mod h (g.cell x w) i
  have cz := line_mod h (g.cell z a) j
  have ct := line_mod h (g.cell t a) j
  have hor := p.col.ver
  have ver := p.row.ver
  unfold Order at hor ver
  have low : field L j (g.cell z a) % 2 = 0 := p.col.low
  have last : field L j (g.cell t a) % 2 = 0 := p.col.last
  simp only [allAt,g.row,hor,p.row.low,p.row.last] at rv rw'
  simp only [allAt,g.col,ver,low,last] at cz ct
  change (N L g x v + N L g y v + N L g z v + N L g t v) % 4 = _ at rv
  change (N L g x w + N L g y w + N L g z w + N L g t w) % 4 = _ at rw'
  change (N L g z a + N L g z b + N L g z v + N L g z w) % 4 = _ at cz
  change (N L g t a + N L g t b + N L g t v + N L g t w) % 4 = _ at ct
  have := p.xv; have := p.xw; have := p.za; have := p.ta
  have := small h l z v; have := small h l z w
  have := small h l t v; have := small h l t w
  have no := isolated p.col.ver p.row.ver p.ta p.xw yb
  omega

theorem classify (h : Double L) (l : Light L g) (p : Named L g x y z t a b v w) :
    shapes (N L g y b) (N L g z b) (N L g t b) (N L g y v) (N L g y w)
      (N L g z v) (N L g t v) (N L g z w) (N L g t w) := by
  have rb := p.row.second
  have cy : sum4 (fun r => N L g y r) = 6 := p.col.second
  rw [p.col.ver] at rb
  rw [p.row.ver] at cy
  have ya : N L g y a = 2 := p.col.again
  have xb := p.row.again
  have := small h l z b; have := small h l t b
  have := small h l y v; have := small h l y w
  rcases small h l y b with yb|yb
  · have zb : N L g z b = 2 := by omega
    have tb : N L g t b = 2 := by omega
    have yv : N L g y v = 2 := by omega
    have yw : N L g y w = 2 := by omega
    exact .inl ⟨yb,zb,tb,yv,yw,common p h l yb zb tb yv yw⟩
  apply both_pos p _ h l
  exact ⟨p.col.ver,p.row.ver,p.row.meets,ya,xb,yb,.inr ⟨p.za,p.ta⟩,
    by unfold Split; omega,.inr ⟨p.xv,p.xw⟩,by unfold Split; omega⟩

end Ternary.Active.Refine.PlaneCut
