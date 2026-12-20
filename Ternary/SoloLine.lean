import Ternary.MaxPrice

namespace Ternary.Active.Refine.Foot.Offset.SoloLine
open Chart Lower Corner
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Prop} {r : Nat}
  {i j k : Fin d} {x : Window d} {a b c : Fin 3}

structure Board (L : List (Box d)) (K : Window d → Prop) : Prop where
  w : Five L
  closed : ∀ {x i}, K x → serves L i x → ∀ u, K (put x i u)
  all : ∀ {x i}, K x → serves L i x → pure L i (put x i none) ∧
    9 ≤ actual L i (put x i none)

noncomputable def V (L : List (Box d)) (K : Window d → Prop) (r : Nat) (x : Window d) (i : Fin d) :=
  if K x ∧ rank L i = r then vote L x i else 0

def D (i j : Fin d) := if j=i then 1 else 0
noncomputable def R (L : List (Box d)) (r : Nat) (i : Fin d) : Nat := by
  classical exact if rank L i = r then 1 else 0
def line (x : Window d) (i : Fin d) (a : Fin 3) := put x i (some a)

theorem veq : V L K r x i = 1 ↔ K x ∧ rank L i = r ∧ serves L i x := by
  by_cases h : K x <;> by_cases e : rank L i = r <;> simp [V,vote,h,e]

theorem cap (x : Window d) (i : Fin d) : V L K r x i ≤ 1 := by
  unfold V vote; split
  · split <;> decide
  decide

theorem unmask (s : V L K r x i = 1) : V L K r x = vote L x := by
  obtain ⟨h,e,u⟩ := veq.mp s
  funext j
  by_cases q : serves L j x
  · have g := Nat.le_antisymm (q.1.2 i u.1.1) (u.1.2 j q.1.1)
    simp [V,h,g,e]
  simp [V,vote,q]

theorem move {u : Fin 3} (x : Window d) (ij : i ≠ j) (a : Fin 3) :
    line (line x i a) j u = line (line x j u) i a := put_comm _ i j _ _ ij

namespace Board
variable (f : Board L K)
include f

theorem own (s : V L K r x i = 1) (a : Fin 3) : V L K r (line x i a) i = 1 := by
  obtain ⟨h,e,u⟩ := veq.mp s
  exact veq.mpr ⟨f.closed h u _,e,keep u _⟩

theorem stay (x : Window d) (i : Fin d) (a : Fin 3) :
    V L K r (line x i a) i = V L K r x i := by
  by_cases z : V L K r x i = 1
  · exact (f.own z a).trans z.symm
  have u : V L K r (line x i a) i ≠ 1 := by
    intro p
    obtain ⟨h,e,g⟩ := veq.mp p
    have m : V L K r (put (line x i a) i (axis x i)) i = 1 := veq.mpr ⟨f.closed h g _,e,keep g _⟩
    simp only [line,put_twice,put_back] at m
    exact z m
  have := cap (L:=L) (K:=K) (r:=r) x i
  have := cap (L:=L) (K:=K) (r:=r) (line x i a) i
  omega

theorem fan (s : V L K r x i = 1) (ij : i ≠ j) (q : rank L j = r) (t : Triple a b c) :
    V L K r (line x i a) j + V L K r (line x i b) j + V L K r (line x i c) j = 2 := by
  obtain ⟨h,e,u⟩ := veq.mp s
  obtain ⟨p,z⟩ := f.all h u
  have m := twice f.w p z ij (e.trans q.symm) t
  rw [unmask (f.own s a),unmask (f.own s b),unmask (f.own s c)]
  simp only [put_twice] at m; exact m

theorem cross (s : V L K r x j = 1) (ij : i ≠ j) (q : rank L i = r) (t : Triple a b c) :
    V L K r (line x i a) j + V L K r (line x i b) j + V L K r (line x i c) j = 2 := by
  have t0 := f.fan s (Ne.symm ij) q t
  obtain ⟨u,p⟩ : ∃ u, V L K r (line x j u) i = 1 := by
    apply Classical.byContradiction; intro h
    have := cap (L:=L) (K:=K) (r:=r) (line x j a) i
    have := cap (L:=L) (K:=K) (r:=r) (line x j b) i
    have := cap (L:=L) (K:=K) (r:=r) (line x j c) i
    have na : V L K r (line x j a) i ≠ 1 := fun e => h ⟨_,e⟩
    have nb : V L K r (line x j b) i ≠ 1 := fun e => h ⟨_,e⟩
    have nc : V L K r (line x j c) i ≠ 1 := fun e => h ⟨_,e⟩
    omega
  have m := f.fan p ij (veq.mp s).2.1 t
  simp only [move x (Ne.symm ij),f.stay] at m; exact m

theorem letters (s : V L K r x i = 1) :
    ∃ b c e, Triple b c e ∧ sumI (V L K r (line x i b)) = 3 ∧
      sumI (V L K r (line x i c)) = 4 ∧ sumI (V L K r (line x i e)) = 4 := by
  obtain ⟨h,_,u⟩ := veq.mp s
  obtain ⟨p,z⟩ := f.all h u
  obtain ⟨b,c,e,t,m⟩ := triple344 f.w p z
  refine ⟨b,c,e,t,?_⟩
  rw [unmask (f.own s b),unmask (f.own s c),unmask (f.own s e)]
  simp only [put_twice] at m; exact m

theorem ordinary (s : V L K r x i = 1) (high : sumI (V L K r x) = 4)
    (q : rank L j = r) : axis x j ≠ none := by
  obtain ⟨h,e,u⟩ := veq.mp s
  obtain ⟨p,_⟩ := f.all h u
  by_cases ij : i=j
  · subst j
    intro y
    rw [←y,put_back] at p
    rw [unmask s] at high
    change crowd L x = 4 at high
    have := p.1.2.2.1
    omega
  have alg : aligned L i (put x i none) := by
    intro v l g
    exact (f.all (f.closed (f.closed h u none) (keep u _) _) g).1.1.2.1
  have a := interior_component f.w p alg ij (same_component (e.trans q.symm))
  rw [axis_put_other _ _ _ _ ij] at a; exact a

theorem bounds (s : V L K r x i = 1) (o : axis x i ≠ none) :
    3 ≤ sumI (V L K r x) ∧ sumI (V L K r x) ≤ 4 := by
  obtain ⟨b,c,e,t,m,n,p⟩ := f.letters s
  cases a : axis x i with
  | none => contradiction
  | some v =>
    have opt : v=b ∨ v=c ∨ v=e := by unfold Triple at t; omega
    rcases opt with rfl|rfl|rfl
    · unfold line at m; rw [←a,put_back] at m; omega
    · unfold line at n; rw [←a,put_back] at n; omega
    · unfold line at p; rw [←a,put_back] at p; omega

end Board
end Ternary.Active.Refine.Foot.Offset.SoloLine
