import Ternary.JuncoFork

/-! A fourth axis cannot make another copy of the same six-pattern projection. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

def mark (a b p u v x : Z) : Z := if x = a then p else if x = b then u else v

def Rainbow (L : Fam) (i j k : Nat) :=
  ∃ f g : Z → Z, (∀ x y, g x = g y → x = y) ∧
    ∀ w ∈ L, w i ≠ f (w j) ∧ w i ≠ g (w k) ∧ f (w j) ≠ g (w k)

theorem Fork.rainbow {p q : Z} (w : Fork L i j k a p q) : Rainbow L i j k := by
  obtain ⟨t,u,s,r,b,c,t0,u0,tu,s0,r0,sr,b0,c0,bc,g,l,m⟩ := w
  refine ⟨mark a s p b c,mark q t p b c,?_,?_⟩
  · intro x y h
    unfold mark at h
    have := exhaust t0 tu u0.symm x
    have := exhaust t0 tu u0.symm y
    grind
  intro x hx
  have h1 (z : x j ≠ a) := g x (mem_cut.mpr ⟨hx,z⟩)
  have h2 (z : x k ≠ t) := l x (mem_cut.mpr ⟨hx,z⟩)
  have h3 (z : x k ≠ u) := m x (mem_cut.mpr ⟨hx,z⟩)
  unfold mark
  have hj := exhaust s0 sr r0.symm (x j)
  have hk := exhaust t0 tu u0.symm (x k)
  grind

theorem force (h : Valid I L) (d : I.Nodup) (hk : k ∈ I) (hl : l ∈ I)
    (kl : k ≠ l) (p : Alive L l)
    (r : ∀ x ∈ L, ∀ y ∈ L, x k = y k → x l = y l) : False := by
  obtain ⟨x,hx,xl⟩ := p 0
  obtain ⟨y,hy,yl⟩ := p 1
  obtain ⟨z,hz,zl⟩ := p 2
  have xy : x k ≠ y k := by
    intro e;have u := r x hx y hy e;rw [xl,yl] at u;contradiction
  have xz : x k ≠ z k := by
    intro e;have u := r x hx z hz e;rw [xl,zl] at u;contradiction
  have yz : y k ≠ z k := by
    intro e;have u := r y hy z hz e;rw [yl,zl] at u;contradiction
  have v := alive (h.slice d hk (z k)) (d.erase _) (erase_in kl.symm hl)
    (mem_cut.mpr ⟨hx,xz⟩) (mem_cut.mpr ⟨hy,yz⟩) (by rw [xl,yl];decide)
  obtain ⟨w,hw,b⟩ := v 2
  obtain ⟨hw,wz⟩ := mem_cut.mp hw
  rcases exhaust xy xz yz (w k) with e|e|e
  · have u := r w hw x hx e;rw [b,xl] at u;contradiction
  · have u := r w hw y hy e;rw [b,yl] at u;contradiction
  · exact wz e

theorem unrepeatable (e : Edge L i j) (p : Edge L i l) (h : Valid I L)
    (d : I.Nodup) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (ij : i ≠ j) (kl : k ≠ l) (a : Rainbow L i j k) (b : Rainbow L i j l) :
    False := by
  obtain ⟨f,g,_,r⟩ := a
  obtain ⟨f',g',pin,s⟩ := b
  have same (v : Z) : f v = f' v := by
    apply Classical.byContradiction;intro y
    obtain ⟨t,ht,ut⟩ := third (f v) (f' v)
    obtain ⟨w,hw,wj,wi⟩ := e.symm.varies h d hj hi ij.symm v t
    have a := (r w hw).1;have b := (s w hw).1;rw [wj] at a b
    exact (exhaust ht ut y (w i)).elim wi (fun z => z.elim a b)
  have live := alive_of_avoid h d hl (fun u => by
    obtain ⟨w,hw,_,y⟩ := p 0 u;exact ⟨w,hw,y⟩)
  refine force h d hk hl kl live ?_
  have opp (w) (hw : w ∈ L) : g (w k) = g' (w l) := by
    obtain ⟨m,n,o⟩ := r w hw
    obtain ⟨_,y,z⟩ := s w hw
    rw [←same] at z
    exact ((exhaust m n o (g' (w l))).resolve_left y.symm).resolve_left z.symm |>.symm
  intro x hx y hy eq
  apply pin
  rw [←opp x hx,←opp y hy,eq]

end Ternary.Junco
