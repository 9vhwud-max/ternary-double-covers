import Ternary.JuncoAlive

/-! The two reverse crosses force a three-letter pattern. -/
namespace Ternary.Junco
open Lower Chart FiberPair
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J : Ax} {L M : Fam} {i j k l : Nat} {a b c : Z} {x y : W}

def Gap (L : Fam) (i j k : Nat) (a p q : Z) :=
  Cross (cut L j a) i k p q ∧
    ∀ t : Z, t ≠ q → ¬Edge (cut L k t) i j

structure Fork (L : Fam) (i j k : Nat) (a p q : Z) where
  t : Z
  u : Z
  s : Z
  r : Z
  b : Z
  c : Z
  t0 : t ≠ q
  u0 : u ≠ q
  tu : t ≠ u
  s0 : s ≠ a
  r0 : r ≠ a
  sr : s ≠ r
  b0 : b ≠ p
  c0 : c ≠ p
  bc : b ≠ c
  base : Cross (cut L j a) i k p q
  left : Cross (cut L k t) i j b s
  right : Cross (cut L k u) i j c r

variable {p q : Z}

theorem fork (e : Edge L i j) (h : Valid I L) (d : I.Nodup)
    (hi : i ∈ I) (hj : j ∈ I) (ij : i ≠ j)
    (g : Gap L i j k a p q) : Nonempty (Fork L i j k a p q) := by
  obtain ⟨t,u,ht,hu,tu⟩ := twoOthers q
  obtain ⟨b,s,l⟩ := crossed (g.2 t ht)
  obtain ⟨c,r,m⟩ := crossed (g.2 u hu)
  have avoid {v w z : Z} (hv : v ≠ q) (f : Cross (cut L k v) i j w z) : z ≠ a := by
    obtain ⟨n,np,nw⟩ := third p w
    obtain ⟨x,hx,xi⟩ := e.aliveCut h d hi hj ij a n
    have xk := g.1.only hx (by rw [xi];exact np)
    obtain ⟨xl,xj⟩ := mem_cut.mp hx
    have xj' := f.only (mem_cut.mpr ⟨xl,by rw [xk];exact hv.symm⟩)
      (by rw [xi];exact nw)
    exact xj' ▸ xj
  have sr : s ≠ r := by
    intro eq;subst r
    obtain ⟨n,nb,nc⟩ := third b c
    obtain ⟨x,hx,xi⟩ := e.aliveCut h d hi hj ij s n
    obtain ⟨xl,xj⟩ := mem_cut.mp hx
    by_cases z : x k = t
    · exact xj (m.only (mem_cut.mpr ⟨xl,by rw [z];exact tu⟩)
        (by rw [xi];exact nc))
    · exact xj (l.only (mem_cut.mpr ⟨xl,z⟩) (by rw [xi];exact nb))
  have all (n : Z) : n = p ∨ n = b ∨ n = c := by
    by_cases np : n = p
    · exact .inl np
    by_cases nb : n = b
    · exact .inr (.inl nb)
    obtain ⟨x,hx,xi⟩ := e.aliveCut h d hi hj ij a n
    have xk := g.1.only hx (by rw [xi];exact np)
    have xl := (mem_cut.mp hx).1
    have z := l.only (mem_cut.mpr ⟨xl,by rw [xk];exact ht.symm⟩)
      (by rw [xi];exact nb)
    have y := m.symm.only (mem_cut.mpr ⟨xl,by rw [xk];exact hu.symm⟩)
      (by rw [z];exact sr)
    exact .inr (.inr (xi.symm.trans y))
  have tri : b ≠ p ∧ c ≠ p ∧ b ≠ c := by
    exact (by decide : ∀ x y z : Z, (∀ n : Z, n=x ∨ n=y ∨ n=z) →
      y ≠ x ∧ z ≠ x ∧ y ≠ z) p b c all
  exact ⟨⟨t,u,s,r,b,c,ht,hu,tu,avoid ht l,avoid hu m,sr,tri.1,tri.2.1,tri.2.2,
    g.1,l,m⟩⟩

theorem Fork.off (f : Fork L i j k a p q) (hx : x ∈ L) (xp : x i = p) : x k ≠ q := by
  intro eq
  have g := f.left.only (mem_cut.mpr ⟨hx,by rw [eq];exact f.t0.symm⟩)
    (by rw [xp];exact f.b0.symm)
  have y := f.right.only (mem_cut.mpr ⟨hx,by rw [eq];exact f.u0.symm⟩)
    (by rw [xp];exact f.c0.symm)
  exact f.sr (g.symm.trans y)

end Ternary.Junco
