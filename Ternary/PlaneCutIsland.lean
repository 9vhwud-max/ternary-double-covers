import Ternary.PlaneCutBlock
import Ternary.Island

/-!
# Double misalignment fills an island plane

A tight frame with two different hole labels in both directions
has odd lines everywhere, not just on its four specified lines.
-/
namespace Ternary.Active.Refine.PlaneCut
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {g : Grid i j}
  {x y z t a b v w : Cut}

theorem Order.covers (o : Order x y z t) (u : Cut) :
    u = x ∨ u = y ∨ u = z ∨ u = t := by
  have e := o (fun s => if u=s then 1 else 0)
  have h : sum4 (fun s => if u=s then 1 else 0) = 1 := by
    cases u with
    | none => decide
    | some q => clear e; revert q; decide
  rw [h] at e
  grind

/-- Parallel lines in each direction have different hole locations. -/
structure Skew (L : List (Box d)) (g : Grid i j) (x y z t a b v w : Cut) : Prop
    extends Frame L g x y z t a b v w where
  rows : N L g z a ≠ N L g z b
  cols : N L g x v ≠ N L g y v

theorem Skew.swap (p : Skew L g x y z t a b v w) :
    Skew L (transpose g) a b v w x y z t := ⟨p.toFrame.swap,p.cols,p.rows⟩

theorem Skew.corners (p : Skew L g x y z t a b v w) :
    N L g z v = N L g z w ∧ N L g z v = N L g t v ∧ N L g z v = N L g t w ∧
    N L g z v = F L g z v t w + 1 := by
  have ha := p.ha; have hb := p.hb; have vx := p.vx; have vy := p.vy
  have := p.rows; have := p.cols
  unfold Split at ha hb vx vy
  have k : N L g z a / 2 + N L g z b / 2 = 1 := by omega
  have l : N L g x v / 2 + N L g y v / 2 = 1 := by omega
  have u := block p.toFrame
  simp only [k,l,forced p.toFrame p.rows] at u
  omega

private theorem even (h : Double L) (g : Grid i j) (z v : Cut) : N L g z v % 2 = 0 := by
  have e := (on_line h i (g.cell z v) z).2
  rw [g.row] at e
  exact e

theorem Skew.row (h : Double L) (p : Skew L g x y z t a b v w) (r : Cut) :
    field L i (g.cell x r) % 2 = 1 ∧ ∃ u, N L g u r = 0 := by
  have m := line_mod h (g.cell x r) i
  have hor := p.hor
  unfold Order at hor
  simp only [allAt,g.row,hor] at m
  change (N L g x r + N L g y r + N L g z r + N L g t r) % 4 = _ at m
  have ha := p.ha; have hb := p.hb; have vx := p.vx; have vy := p.vy
  unfold Split at ha hb vx vy
  have ne := p.cols
  have e := p.corners
  have ev := even h g z v
  rcases p.ver.covers r with rfl|rfl|rfl|rfl
  · rw [p.xa,p.ya] at m
    exact ⟨by omega,by rcases ha with e|e; exact ⟨z,e.1⟩; exact ⟨t,e.2⟩⟩
  · rw [p.xb,p.yb] at m
    exact ⟨by omega,by rcases hb with e|e; exact ⟨z,e.1⟩; exact ⟨t,e.2⟩⟩
  · refine ⟨by omega,?_⟩
    by_cases ex : N L g x r = 0
    · exact ⟨x,ex⟩
    exact ⟨y,by omega⟩
  · refine ⟨by omega,?_⟩
    by_cases ex : N L g x r = 0
    · exact ⟨x,ex⟩
    exact ⟨y,by omega⟩

theorem Skew.through (h : Double L) (p : Skew L g x y z t a b v w)
    (si : serves L i (g.cell x a)) (sj : serves L j (g.cell x a)) (u r : Cut) :
    serves L i (g.cell u r) := by
  have eq := Nat.le_antisymm (si.1.2 j sj.1.1) (sj.1.2 i si.1.1)
  have j' := keep sj r
  rw [g.col] at j'
  obtain ⟨odd,s,zs⟩ := p.row h r
  have i' : serves L i (g.cell x r) :=
    ⟨⟨odd,fun k hk => by rw [eq]; exact j'.1.2 k hk⟩,s,by rw [g.row]; exact zs⟩
  have e := keep i' u
  rw [g.row] at e
  exact e

theorem Skew.both (h : Double L) (p : Skew L g x y z t a b v w)
    (si : serves L i (g.cell x a)) (sj : serves L j (g.cell x a)) (u r : Cut) :
    serves L i (g.cell u r) ∧ serves L j (g.cell u r) ∧ 2 ≤ crowd L (g.cell u r) := by
  have hi := p.through h si sj u r
  have hj : serves L j (g.cell u r) := p.swap.through h sj si r u
  have le (k) : (if k=i then 1 else 0) + (if k=j then 1 else 0) ≤ vote L (g.cell u r) k := by
    by_cases e : k=i
    · subst k; simp [vote,g.apart,hi]
    by_cases e' : k=j
    · subst k; simp [vote,Ne.symm g.apart,hj]
    simp [e,e']
  have m := sumI_mono le
  rw [sumI_add,sumI_delta,sumI_delta] at m
  exact ⟨hi,hj,m⟩

/-- The whole plane is in the same connected set of productive lines. -/
theorem Skew.plane_in (h : Double L) (p : Skew L g x y z t a b v w)
    (si : serves L i (g.cell x a)) (sj : serves L j (g.cell x a))
    {K : Window d → Nat} (cl : ClosedOn L K) (u r : Cut) :
    K (g.cell u r) = K (g.cell x a) := by
  have m := cl _ _ sj r
  have n := cl _ _ (p.through h si sj x r) u
  rw [g.col] at m
  rw [g.row] at n
  exact n.trans m

/-- A double misalignment gives at least eight units of surplus,
however heavy the unnamed corners are. -/
theorem Skew.mass (h : Double L) (p : Skew L g x y z t a b v w) :
    24 ≤ sum4 (fun r => sum4 (fun u => N L g u r)) := by
  have hv := p.ver; have ho := p.hor
  unfold Order at hv ho
  rw [hv]
  simp only [ho,p.xa,p.ya,p.xb,p.yb]
  have ha := p.ha; have hb := p.hb; have vx := p.vx; have vy := p.vy
  unfold Split at ha hb vx vy
  have e := p.corners
  have ev := even h g z v
  omega

/-- No double misalignment if even one of the crossing lines is
intense. By swapping rows, columns, and axes it suffices to check
the first row. -/
theorem aligned_pair (h : Double L) (p : Frame L g x y z t a b v w)
    (si : intense L i (g.cell x a)) (sj : serves L j (g.cell x a)) :
    N L g z a = N L g z b ∨ N L g x v = N L g y v := by
  by_cases e : N L g z a = N L g z b
  · exact .inl e
  right
  apply Classical.byContradiction
  intro ne
  have q : Skew L g x y z t a b v w := ⟨p,e,ne⟩
  obtain ⟨u,_,one⟩ := si.2.2
  rw [g.row] at one
  have := (q.both h si.1 sj u a).2.2
  omega

end Ternary.Active.Refine.PlaneCut
