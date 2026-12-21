import Ternary.FoldPay

/-! At an arm, three regular peaks would force two to use the same box. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}


theorem reg_high (h : RegularPeak L x) : 21 < Junction.bill L x := by
  obtain ⟨_,_,p⟩ := h
  rw [(extreme p.cov p.cap p.pair p.high p.rb p.rc p.qb p.qc).2.1];decide

def Cluster (L : List (Box d)) (y x : Window d) :=
  RegularPeak L x ∧ ∀ i, axis x i ≠ axis y i → Gold L i x ∧ axis x i ≠ none ∧ axis y i ≠ none

private theorem branch (h : RegularPeak L x) (g : Gold L i x) (v : Cut)
    (n : v ≠ none) (a : axis x i ≠ v) :
    ∃ b c, HubBox.Peak L x b c ∧ put x i v = flip b x i := by
  obtain ⟨b,c,r⟩ := h
  have p := r.pair
  obtain ⟨pb,pc,ne⟩ := p.sides r.cov (step_gold g)
  let F := fun t : Cut => if t=v then 1 else 0
  have t := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i) F
  have l : sum4 F = 1 := by
    cases v with
    | none => contradiction
    | some s =>
      rcases (show s=0 ∨ s=1 ∨ s=2 by omega) with rfl|rfl|rfl <;> simp [F,sum4,sum3]
  rw [l] at t
  simp only [F,Ne.symm n,ite_false,a,Nat.zero_add] at t
  split at t
  · rename_i e
    exact ⟨b,c,r,by unfold Chart.flip;rw [e]⟩
  split at t
  · rename_i e
    exact ⟨c,b,⟨r.cov,r.cap,p.swap,r.high,r.rc,r.rb,r.qc,r.qb⟩,by unfold Chart.flip;rw [e]⟩
  contradiction

theorem no_share (p : HubBox.Peak L x b c) (a : Gold L i x) (q : Gold L j x)
    (m : Gold L i z) (n : Gold L j z) (d : i ≠ j) (f : flip b x i = flip b z j) : False := by
  have t := tournament p.cov p.cap p.pair p.five p.rb p.rc p.qb p.qc a q d
  have u : serves L j (flip b x i) := by rw [f];exact keep (step_gold n).1 _
  have v : serves L i (flip b x j) := by
    have s : flip b x j = flip b z i := by
      rw [←flip_back b z j] -- restore z after the exchange
      rw [←f,flip_comm b x i j,flip_back]
    rw [s];exact keep (step_gold m).1 _
  simp [vote,u,v] at t

theorem three_arms {p : Window d} (a : RegularPeak L x) (l : RegularPeak L z)
    (r : RegularPeak L u) (gx : Gold L i x ∧ Gold L j x ∧ Gold L k x)
    (gz : Gold L i z ∧ Gold L j z ∧ Gold L k z)
    (gu : Gold L i u ∧ Gold L j u ∧ Gold L k u)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (mx : put x i (axis p i) = p) (mz : put z j (axis p j) = p)
    (mu : put u k (axis p k) = p)
    (ix : axis x i ≠ axis p i) (jz : axis z j ≠ axis p j) (ku : axis u k ≠ axis p k)
    (oi : axis p i ≠ none) (oj : axis p j ≠ none) (ok : axis p k ≠ none) : False := by
  obtain ⟨b,c,px,ex⟩ := branch a gx.1 _ oi ix
  obtain ⟨e,f,pz,ez⟩ := branch l gz.2.1 _ oj jz
  obtain ⟨s,t,pu,eu⟩ := branch r gu.2.2 _ ok ku
  rw [mx] at ex;rw [mz] at ez;rw [mu] at eu
  have be : b ≠ e := by
    rintro rfl;exact no_share px gx.1 gx.2.1 gz.1 gz.2.1 ij (ex.symm.trans ez)
  have bs : b ≠ s := by
    rintro rfl;exact no_share px gx.1 gx.2.2 gu.1 gu.2.2 ik (ex.symm.trans eu)
  have es : e ≠ s := by
    rintro rfl;exact no_share pz gz.2.1 gz.2.2 gu.2.1 gu.2.2 jk (ez.symm.trans eu)
  have mb : b ∈ atPoint L p := by rw [ex];exact Free.Cross.move px.pair.2.1 i
  have me : e ∈ atPoint L p := by rw [ez];exact Free.Cross.move pz.pair.2.1 j
  have ms : s ∈ atPoint L p := by rw [eu];exact Free.Cross.move pu.pair.2.1 k
  have pos : count L p ≠ 0 := by
    rw [←point_size];intro z;rw [List.length_eq_zero_iff.mp z] at mb;contradiction
  have weak : OnWeak L i p := by rw [ex]; exact (fixed _ _ _ _).mpr gx.1.1.1
  obtain ⟨g,v,q⟩ := two (positive px.cov weak pos)
  simp only [q,List.mem_cons,List.not_mem_nil,or_false] at mb me ms
  grind

private theorem ext_row (x y : Window d) (h : ∀ i, axis x i = axis y i) : x = y := by
  induction d with
  | zero => rfl
  | succ n ih => exact Prod.ext (h 0) (ih x.2 y.2 (fun j => h j.succ))

private theorem row_eq (e : ∀ t, i ≠ t → axis x t = axis z t) :
    put x i (axis z i) = z := by
  apply ext_row;intro t
  by_cases a : i=t
  · subst t; rw [axis_put_self]
  rw [axis_put_other _ _ _ _ a];exact e t a

private theorem apart_one (h : Double L) (w : Five L) (e : 21 < Junction.bill L x)
    (ez : 21 < Junction.bill L z) (q : Gold L i x) (ne : x ≠ z) (nz : axis z i ≠ none)
    (same : ∀ t, i ≠ t → axis x t = axis z t) : False := by
  have r := row_eq same
  have n := five w (Junction.large_full (by omega : 18 < Junction.bill L z)).1
  have m : arm L z = 1 := by
    cases s : axis z i with
    | none => contradiction
    | some k =>
      rw [s] at r
      rw [←r]
      exact ord_arm h w (by omega : 18 < Junction.bill L x) q k (r ▸ ne.symm)
  simp [arm,n] at m



private theorem member_info (t : Cluster L y x) (i : Fin d)
    (a : axis x i ≠ axis y i) : Gold L i x ∧ axis x i ≠ none ∧ axis y i ≠ none :=
  t.2 i a

private theorem same_out (s : Same x z y) (f : Fan x y i j k) (t : Fin d)
    (l : i ≠ t) (m : j ≠ t) (r : k ≠ t) : axis x t = axis z t := by
  have a := (f t).2 (by grind)
  have b := s t
  grind

private theorem two_diff (h : Double L) (w : Five L) (_a : Cluster L y x)
    (b : Cluster L y z) (c : Cluster L y u) (s : Same x z y) (v : Same x u y)
    (f : Fan x y i j k) (ne : z ≠ u) :
    ¬ (axis z i = axis u i ∧ axis z j = axis u j) ∧
    ¬ (axis z j = axis u j ∧ axis z k = axis u k) ∧
    ¬ (axis z k = axis u k ∧ axis z i = axis u i) := by
  have no (r : Fin d) (m : r=i ∨ r=j ∨ r=k) (p : ∀ t, r ≠ t →
      t=i ∨ t=j ∨ t=k → axis z t = axis u t) : False := by
    have t := ((f r).1 m).2.2
    apply apart_one h w (reg_high b.1) (reg_high c.1) (member_info b r ((s r).mp t)).1 ne
      (member_info c r ((v r).mp t)).2.1
    intro t l
    by_cases q : t=i ∨ t=j ∨ t=k
    · exact p t l q
    have a := (f t).2 q
    have b := s t;have c := v t
    grind
  refine ⟨fun l => no k (by simp) ?_,fun l => no i (by simp) ?_,fun l => no j (by simp) ?_⟩
  all_goals grind

private theorem two_choices (a b c d : Cut)
    (na : a ≠ none) (nb : b ≠ none) (nc : c ≠ none) (nd : d ≠ none)
    (u : a ≠ d) (v : b ≠ d) (w : c ≠ d) :
    a=b ∨ b=c ∨ c=a := by
  cases a <;> cases b <;> cases c <;> cases d <;> try contradiction
  simp only [ne_eq,Option.some.injEq] at *;omega


private theorem straddle (a : Cluster L y x)
    (l : Cluster L y z) (r : Cluster L y u) (s : Same x z y) (v : Same x u y)
    (f : Fan x y i j k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (d : axis x i ≠ axis z i) (ez : axis z i = axis u i)
    (q : axis x j = axis z j) (t : axis x k = axis u k)
    (rz : axis x k ≠ axis z k) (ru : axis x j ≠ axis u j) : False := by
  let m := put x i (axis z i)
  have l1 : axis m i = axis z i := axis_put_self _ _ _
  have l2 (r) (n : i ≠ r) : axis m r = axis x r := axis_put_other _ _ _ _ n
  have left : put z k (axis m k) = m := by
    apply row_eq;intro a ne
    by_cases ia : i=a
    · subst a;exact l1.symm
    rw [l2 a ia]
    by_cases ja : j=a
    · subst a;exact q.symm
    exact (same_out s f a ia ja ne).symm
  have right : put u j (axis m j) = m := by
    apply row_eq;intro a ne
    by_cases ia : i=a
    · subst a;exact (l1.trans ez).symm
    rw [l2 a ia]
    by_cases ka : k=a
    · subst a;exact t.symm
    exact (same_out v f a ia ne ka).symm

  have xx := (f i).1 (by simp)
  have yy := (f j).1 (by simp)
  have zz := (f k).1 (by simp)
  have ix := a.2 _ xx.2.2;have jx := a.2 _ yy.2.2;have kx := a.2 _ zz.2.2
  have iz := l.2 _ ((s _).mp xx.2.2);have jz := l.2 _ ((s _).mp yy.2.2)
  have kz := l.2 _ ((s _).mp zz.2.2)
  have iu := r.2 _ ((v _).mp xx.2.2);have ju := r.2 _ ((v _).mp yy.2.2)
  have ku := r.2 _ ((v _).mp zz.2.2)
  apply three_arms (p:=m) a.1 r.1 l.1 ⟨ix.1,jx.1,kx.1⟩ ⟨iu.1,ju.1,ku.1⟩
    ⟨iz.1,jz.1,kz.1⟩ ij ik jk (by rw [l1]) right left
  · rwa [l1]
  · rw [l2 _ ij];exact Ne.symm ru
  · rw [l2 _ ik];exact Ne.symm rz
  · rw [l1];exact iz.2.1
  · rw [l2 _ ij];exact jx.2.1
  rw [l2 _ ik];exact kx.2.1

private theorem turn (f : Fan x y i j k) : Fan x y j k i := by
  intro t;have := f t;grind


theorem no_trio (h : Double L) (w : Five L) (a : Cluster L y x)
    (l : Cluster L y z) (r : Cluster L y u) (s : Same x z y) (v : Same x u y)
    (f : Fan x y i j k) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (xz : x ≠ z) (xu : x ≠ u) (zu : z ≠ u) : False := by
  have t (a : Fin d) (m : a=i ∨ a=j ∨ a=k) :
      axis x a=axis z a ∨ axis z a=axis u a ∨ axis u a=axis x a := by
    have q := (f a).1 m
    have d := (s a).mp q.2.2
    have m := (v a).mp q.2.2
    exact two_choices _ _ _ _ q.1 (member_info l a d).2.1
      (member_info r a m).2.1 q.2.1 q.2.2 d m

  have m : Same x x y := fun _ => Iff.rfl
  have ix := two_diff h w a a l m s f xz
  have jx := two_diff h w a a r m v f xu
  have kx := two_diff h w a l r s v f zu
  have ei := t i (by simp)
  have ej := t j (by simp)
  have ek := t k (by simp)

  have aa := straddle a l r s v f ij ik jk
  have ab := straddle a r l v s f ij ik jk
  have ba := straddle a l r s v (turn f) jk ij.symm ik.symm
  have bb := straddle a r l v s (turn f) jk ij.symm ik.symm
  have ca := straddle a l r s v (turn (turn f)) ik.symm jk.symm ij
  have cb := straddle a r l v s (turn (turn f)) ik.symm jk.symm ij
  grind


end Ternary.Active.Refine.Foot.Offset.Front.Purse
