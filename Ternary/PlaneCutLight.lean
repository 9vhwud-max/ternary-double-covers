import Ternary.PlaneCutIsland
import Ternary.CornerLight

/-!
# Two intersecting intense lines in a light island

The two forward bands can be recovered without fixing the hole labels
in advance. Their four positive triples fill a twelve-window cross.
-/
namespace Ternary.Active.Refine.PlaneCut
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {g : Grid i j}
  {x y z t a b v w : Cut} {K : Window d → Nat}

private theorem two (s : serves L i c) (t : serves L j c) (ne : i ≠ j) : 2 ≤ crowd L c := by
  have p (k) : (if k=i then 1 else 0) + (if k=j then 1 else 0) ≤ vote L c k := by
    by_cases e : k=i
    · subst k; simp [vote,ne,s]
    by_cases f : k=j
    · subst k; simp [vote,Ne.symm ne,t]
    simp [e,f]
  have := sumI_mono p
  rw [sumI_add,sumI_delta,sumI_delta] at this
  exact this

private theorem mute (h : Double L) (s : intense L i c) (z : count L c = 0)
    (ne : i ≠ j) (eq : rank L i = rank L j) : field L j c % 2 = 0 := by
  have one := unique_one h z s
  by_cases oj : field L j c % 2 = 1
  · have j' : serves L j c :=
      ⟨⟨oj,fun k hk => by rw [←eq]; exact s.1.1.2 k hk⟩,axis c j,by rw [put_back,z]⟩
    have := two s.1 j' ne
    omega
  omega

private theorem choose (h : Double L) (si : intense L i (g.cell x a))
    (sj : intense L j (g.cell x a)) :
    ∃ b v w, Order a b v w ∧ field L i (g.cell x b) % 2 = 1 ∧
      field L i (g.cell x v) % 2 = 0 ∧ field L i (g.cell x w) % 2 = 0 := by
  let f (r) := field L i (g.cell x r) % 2
  obtain ⟨v,w,b,le,le',re⟩ := arrange f a
  have o : Order a b v w := by intro q; have := re q; omega
  have eq := Nat.le_antisymm (sj.1.1.2 i si.1.1.1) (si.1.1.2 j sj.1.1.1)
  obtain ⟨r,hr⟩ := sj.1.2
  have hot : intense L j (put (g.cell x a) j r) := by
    have e := (same L j (g.cell x a) r).1
    by_cases e' : intense L j (put (g.cell x a) j r)
    · exact e'
    simp [extra,sj,e'] at e
  have low := mute h hot hr (Ne.symm g.apart) eq
  rw [g.col] at low
  have hi : f a = 1 := si.1.1.1
  have lo : f v = 0 := by
    change f r = 0 at low
    rcases o.covers r with e|e|e|e <;> rw [e] at low <;> omega
  have m := field_line L (g.cell x a) i j g.apart
  simp only [g.col] at m
  have par := o (fun r => field L i (g.cell x r))
  simp only [sum4] at par
  unfold f at le le' hi lo
  exact ⟨b,v,w,o,by omega,lo,by omega⟩

private theorem tight (h : Double L) (l : Light L g)
    (s : selected L (rank L) i (g.cell x a)) :
    serves L i (g.cell x a) ∧ sum4 (fun u => N L g u a) = 6 := by
  have e := line_mod h (g.cell x a) i
  rw [s.1] at e
  have lo := odd_line_mass h (g.cell x a) i s.1
  have mass : sum4 (fun u => N L g u a) = 6 := by
    have := l none a; have := l (some 0) a; have := l (some 1) a; have := l (some 2) a
    simp only [N,allAt,sum4,sum3,g.row] at *
    omega
  refine ⟨⟨s,?_⟩,mass⟩
  apply Classical.byContradiction
  intro no
  have nz (u) : 2 ≤ N L g u a := by
    have e := (on_line h i (g.cell x a) u).2
    have ne : count L (put (g.cell x a) i u) ≠ 0 := fun z => no ⟨u,z⟩
    rw [g.row] at e ne
    unfold N; omega
  have := nz none; have := nz (some 0); have := nz (some 1); have := nz (some 2)
  simp only [sum4,sum3] at mass
  omega

structure Band (L : List (Box d)) (g : Grid i j) (x a b v w : Cut) : Prop where
  ver : Order a b v w
  first : serves L i (g.cell x a)
  next : serves L i (g.cell x b)
  low : field L i (g.cell x v) % 2 = 0
  last : field L i (g.cell x w) % 2 = 0
  top : sum4 (fun u => N L g u a) = 6
  second : sum4 (fun u => N L g u b) = 6
  meets : N L g x a = 2
  again : N L g x b = 2

theorem Band.flip (p : Band L g x a b v w) : Band L g x a b w v :=
  ⟨p.ver.back,p.first,p.next,p.last,p.low,p.top,p.second,p.meets,p.again⟩

private theorem choose_band (h : Double L) (l : Light L g)
    (si : intense L i (g.cell x a)) (sj : intense L j (g.cell x a)) :
    ∃ b v w, Band L g x a b v w := by
  obtain ⟨b,v,w,o,ob,ev,ew⟩ := choose h si sj
  have eq := Nat.le_antisymm (si.1.1.2 j sj.1.1.1) (sj.1.1.2 i si.1.1.1)
  have jb := keep sj.1 b
  rw [g.col] at jb
  have ib : selected L (rank L) i (g.cell x b) :=
    ⟨ob,fun k hk => by rw [eq]; exact jb.1.2 k hk⟩
  obtain ⟨bi,sb⟩ := tight h l ib
  have pos (r) (ri : serves L i (g.cell x r)) : N L g x r = 2 := by
    have rj := keep sj.1 r
    rw [g.col] at rj
    have two' := two ri rj g.apart
    have ne : count L (g.cell x r) ≠ 0 := by
      intro z
      have hot : intense L j (g.cell x r) := by
        have e := (same L j (g.cell x a) r).1
        rw [g.col] at e
        by_cases e' : intense L j (g.cell x r)
        · exact e'
        simp [extra,sj,e'] at e
      have := unique_one h z hot
      omega
    have m := (on_line h i (g.cell x r) x).2
    rw [g.row] at m
    have := l x r
    unfold N
    omega
  exact ⟨b,v,w,o,si.1,bi,ev,ew,(tight h l si.1.1).2,sb,pos a si.1,pos b bi⟩

structure Strip (L : List (Box d)) (g : Grid i j) (x y z t a b v w : Cut) : Prop where
  row : Band L g x a b v w
  col : Band L (transpose g) a x y z t

theorem extract (h : Double L) (l : Light L g)
    (si : intense L i (g.cell x a)) (sj : intense L j (g.cell x a)) :
    ∃ y z t b v w, Strip L g x y z t a b v w := by
  obtain ⟨b,v,w,r⟩ := choose_band h l si sj
  have l' : Light L (transpose g) := fun u s => l s u
  obtain ⟨y,z,t,c⟩ := choose_band (x:=a) (a:=x) h l' sj si
  exact ⟨y,z,t,b,v,w,r,c⟩

theorem Strip.flip (p : Strip L g x y z t a b v w) : Strip L g x y t z a b v w :=
  ⟨p.row,p.col.flip⟩

theorem Strip.turn (p : Strip L g x y z t a b v w) : Strip L g x y z t a b w v :=
  ⟨p.row.flip,p.col⟩

theorem Strip.cover (p : Strip L g x y z t a b v w) (cl : ClosedOn L K)
    (here : K (g.cell x a) = 1) (u r : Cut) :
    K (g.cell u a) = 1 ∧ K (g.cell u b) = 1 ∧
    K (g.cell x r) = 1 ∧ K (g.cell y r) = 1 := by
  have first (u) := cl _ _ p.row.first u
  have next (u) := cl _ _ p.row.next u
  have left (r) := cl _ _ p.col.first r
  have right (r) := cl _ _ p.col.next r
  simp only [transpose,g.row,g.col] at first next left right
  exact ⟨(first u).trans here,(next u).trans ((left b).trans here),
    (left r).trans here,(right r).trans ((first y).trans here)⟩

theorem Strip.mass (p : Strip L g x y z t a b v w) :
    sum4 (fun u => N L g u a) + sum4 (fun u => N L g u b) +
      (N L g x v + N L g x w) + (N L g y v + N L g y w) + N L g y b = 18 := by
  have c : sum4 (fun r => N L g x r) = 6 := p.col.top
  have e : sum4 (fun r => N L g y r) = 6 := p.col.second
  rw [p.row.ver] at c e
  simp only [p.row.top,p.row.second]
  have := p.row.meets; have := p.row.again
  have ya : N L g y a = 2 := p.col.again
  omega

end Ternary.Active.Refine.PlaneCut
