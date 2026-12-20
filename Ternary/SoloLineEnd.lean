import Ternary.SoloLineSym
namespace Ternary.Active.Refine.Foot.Offset.SoloLine
open Chart Lower Corner
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Prop} {r : Nat}
  {i j k : Fin d} {x : Window d} {a b c : Fin 3}

namespace Board
variable (f : Board L K) {u v w : Fin 3}
include f

theorem distinct (p : Step L K r x i a b c) (t : Step L K r x k u v w)
    (ik : i ≠ k) (ij : i ≠ j) (kj : k ≠ j)
    (j0 : V L K r x j = 1) (j1 : V L K r (line x i b) j = 1)
    (j2 : V L K r (line x k v) j = 1) : False := by
  obtain ⟨_,_,_,q⟩ := f.pick j0 p.high
  have h := f.sym p q ij j1
  have g := f.sym t q kj j2
  have m := (f.formula q (Ne.symm ij) p.here h k).1
  rw [t.here,g] at m
  simp [D,R,(veq.mp t.here).2.1,kj,Ne.symm ik] at m

theorem lowOff (p : Step L K r x i a b c) (ik : i ≠ k)
    (h : V L K r x k = 1) (s : V L K r (line x i c) k = 1) :
    V L K r (line x i b) k = 0 := by
  have t := f.two p ik (veq.mp h).2.1
  rw [h,s] at t; omega

theorem transfer (p : Step L K r x i a b c) (t : Step L K r x k u v w)
    (ik : i ≠ k) (hi : V L K r (line x k w) i = 1) (hk : V L K r (line x i c) k = 1) :
    ∃ n, V L K r x n = 1 ∧ V L K r (line x i c) n = 1 ∧ n ≠ i ∧ n ≠ k ∧
      ∀ l, V L K r (line (line x i c) k w) l + D n l = R L r l := by
  let Y := line x i c
  have back : Step L K r Y i c b a := by
    refine ⟨f.own p.here c,p.next,axis_put_self _ _ _,
      ⟨Ne.symm p.tr.2.2,Ne.symm p.tr.2.1,Ne.symm p.tr.1⟩,?_,?_⟩
    · unfold Y line; rw [put_twice]; exact p.low
    unfold Y line; rw [put_twice,←p.ax,put_back]; exact p.high
  obtain ⟨aa,bb,cc,q⟩ := f.pick hk p.next
  have h : bb=v := by
    have ai : V L K r (line Y k bb) i = 0 := by
      by_cases v : V L K r (line Y k bb) i = 1
      · have g := f.sym q back (Ne.symm ik) v
        unfold Y line at g
        rw [put_twice] at g
        have s := f.lowOff p ik t.here hk
        unfold line at s; omega
      have := cap (L:=L) (K:=K) (r:=r) (line Y k bb) i; omega
    unfold Y at ai; rw [move x ik,f.stay] at ai
    have n : bb ≠ u := by
      intro e; rw [e] at ai; unfold line at ai
      rw [←t.ax,put_back,p.here] at ai; contradiction
    have m : bb ≠ w := by intro e; rw [e,hi] at ai; contradiction
    have h := t.tr; unfold Triple at h; omega
  have z : cc=w := by
    have ha := q.ax
    unfold line at ha
    rw [axis_put_other _ _ _ _ ik,t.ax] at ha
    have eq : u=aa := Option.some.inj ha
    have g := t.tr; have e := q.tr
    unfold Triple at *; omega
  subst bb; subst cc
  obtain ⟨n,kn,n0,n1⟩ := f.partner q
  have ni : n ≠ i := by
    intro b0; subst n
    have e := f.sym q back (Ne.symm ik) n1
    unfold Y line at e
    rw [put_twice] at e
    have s := f.lowOff p ik t.here hk
    unfold line at s; omega
  have atX : V L K r x n = 1 := by
    have eq := f.two p (Ne.symm ni) (veq.mp n0).2.1
    rw [n0] at eq
    by_cases m : V L K r (line x i b) n = 1
    · have ny : V L K r (line Y i b) n = 1 := by
        unfold Y line; rw [put_twice]; exact m
      exact False.elim (f.distinct back q ik (Ne.symm ni) kn n0 ny n1)
    omega
  exact ⟨n,atX,n0,ni,Ne.symm kn,fun l => (f.formula q kn n0 n1 l).2⟩

theorem conflict (p : Step L K r x i a b c) : False := by
  obtain ⟨j,ij,j0,j1⟩ := f.partner p
  obtain ⟨k,k0,ik,kj⟩ : ∃ k, V L K r x k = 1 ∧ i ≠ k ∧ k ≠ j := by
    apply Classical.byContradiction; intro no
    have bound (k) : V L K r x k ≤ D i k + D j k := by
      have h := cap (L:=L) (K:=K) (r:=r) x k
      by_cases a : k=i
      · rw [show D i k = 1 by simp [D,a]]; omega
      by_cases b : k=j
      · rw [show D j k = 1 by simp [D,b]]; omega
      have z : V L K r x k ≠ 1 := fun e => no ⟨k,e,Ne.symm a,b⟩
      omega
    have m := sumI_mono bound
    rw [sumI_add,delta,delta,p.high] at m; omega
  obtain ⟨u,v,w,t⟩ := f.pick k0 p.high
  have hk : V L K r (line x i c) k = 1 := by
    simpa [D,R,(veq.mp k0).2.1,kj] using (f.formula p ij j0 j1 k).2
  have hi : V L K r (line x k w) i = 1 := by
    have ne : V L K r (line x k v) i ≠ 1 := by
      intro e
      have s := f.sym t p (Ne.symm ik) e
      have := f.lowOff p ik k0 hk; omega
    have e := f.two t (Ne.symm ik) (veq.mp p.here).2.1
    have := cap (L:=L) (K:=K) (r:=r) (line x k w) i
    rw [p.here] at e; omega
  obtain ⟨n,n0,n1,ni,nk,gn⟩ := f.transfer p t ik hi hk
  obtain ⟨m,m0,m1,mi,mk,gm⟩ := f.transfer t p (Ne.symm ik) hk hi
  have eq : n=m := by
    have e := gn n; have g := gm n
    rw [move x ik,show D n n = 1 by simp [D]] at e
    unfold D at g; split at g
    · assumption
    omega
  subst m
  obtain ⟨l,kl,l0,l1⟩ := f.partner t
  have jl : j ≠ l := by
    intro e; subst l
    exact f.distinct p t ik ij kl j0 j1 l1
  have il : i ≠ l := by
    intro e; subst l
    have := f.lowOff t (Ne.symm ik) p.here hi; omega
  have nj : n ≠ j := by
    intro e; subst n
    have := f.lowOff p ij j0 n1; omega
  have nl : n ≠ l := by
    intro e; subst n
    have := f.lowOff t kl l0 m1; omega
  have count (z) : D i z + D j z + D k z + D l z + D n z ≤ V L K r x z := by
    by_cases h : z=i
    · subst z; simp [D,p.here,ij,ik,il,Ne.symm ni]
    by_cases u : z=j
    · subst z; simp [D,j0,h,Ne.symm kj,jl,Ne.symm nj]
    by_cases g : z=k
    · subst z; simp [D,k0,h,u,kl,Ne.symm nk]
    by_cases o : z=l
    · subst z; simp [D,l0,h,u,g,Ne.symm nl]
    by_cases y : z=n
    · subst z; simp [D,h,u,g,o,n0]
    simp [D,h,u,g,o,y]
  have bad := sumI_mono count
  simp only [sumI_add,delta,p.high] at bad; omega

end Board

theorem impossible (_h : Double L) (w : Five L)
    (closed : ∀ {x i}, K x → serves L i x → ∀ u, K (put x i u))
    (all : ∀ {x i}, K x → serves L i x → pure L i (put x i none) ∧ 9 ≤ actual L i (put x i none))
    (hx : K x) (s : serves L i x) : False := by
  have f : Board L K := ⟨w,closed,all⟩
  have v : V L K (rank L i) x i = 1 := veq.mpr ⟨hx,rfl,s⟩
  obtain ⟨_,b,_,_,_,h,_⟩ := f.letters v
  obtain ⟨_,_,_,p⟩ := f.pick (f.own v b) h
  exact f.conflict p

end Ternary.Active.Refine.Foot.Offset.SoloLine
