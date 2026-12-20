import Ternary.DualParallel

/-! A double-priced pair must exhibit parallel completions: along
each free axis, either reuse a box with the same side or switch boxes. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {K : Window d → Nat}

open Carrier
variable {p : Pair d} {y : Window d}

def Witness (L : List (Box d)) (x : Window d) (i : Fin d) (b : Box d) :=
  b ∈ L ∧ isPair (axis b i) = 1 ∧ edge (axis b i) (axis x i) = 0 ∧
    ∀ j, i ≠ j → edge (axis b j) (axis x j) = 1

private theorem joint (cov : Double L) (w : Five L) (k : dist p.1 p.2 ≤ 5)
    (a : Claim L K p x) (b : Claim L K p y) :
    ∃ i, axis p.1 i ≠ axis p.2 i ∧ Common L i x p.1 p.2 ∧ Common L i y p.1 p.2 := by
  apply Classical.byContradiction; intro no
  have cell (z) (e : Claim L K p z) (i) :
      primary L z i = 0 ∨ (primary L z i = 1 ∧ axis p.1 i ≠ axis p.2 i ∧ Common L i z p.1 p.2) := by
    by_cases u : serves L i z
    · by_cases m : count L (put z i none) = 0
      · exact Or.inr ⟨by simp [primary,m,vote,u],Carrier.split cov e.2.2 u,complete cov e.2.2 u m⟩
      simp [primary,m]
    simp [primary,vote,u]
  have row (i) : primary L x i + primary L y i ≤ if axis p.1 i = axis p.2 i then 0 else 1 := by
    rcases cell x a i with e|⟨e,t,r⟩ <;> rcases cell y b i with f|⟨f,s,v⟩
    · omega
    · simp [s,e,f]
    · simp [t,e,f]
    exact False.elim (no ⟨i,t,r,v⟩)
  have u := sumI_mono row; rw [sumI_add] at u
  have l := (size_spec w a.2.1).2.2.1
  have r := (size_spec w b.2.1).2.2.1
  unfold dist at k; unfold Carrier.stars at l r; omega

private theorem edge_unique (s t : Side) (u v : Cut) (n : u ≠ v)
    (a : edge s u = 1) (b : edge s v = 1) (c : edge t u = 1) (g : edge t v = 1) :
    s = t := by
  cases u <;> cases v <;> cases s <;> cases t <;>
    simp [edge,overlap,Side.hit] at * <;> grind

private theorem owns (p : Pair d) (a : Claim L K p x) (j : Fin d) :
    edge (axis p.1 j) (axis x j) = 1 := by
  have e : p.1 ∈ atPoint L x := by simp [a.2.2]
  obtain ⟨m,h⟩ := Foot.Offset.Carrier.marked.mp e
  have l : p.1 ∈ carriers L j x := carried (u:=axis x j) m (by rw [put_back,h])
  have f := in_line (List.mem_filter.mp l).2 (axis x j)
  rw [put_back,h] at f
  exact f.symm

theorem parallel_witness (cov : Double L) (w : Five L) (doubled : doubleSlot L K p = 1)
    (j : Fin d) (agr : axis p.1 j = axis p.2 j) :
    ∃ x u v i b c, u ≠ v ∧ i ≠ j ∧ Claim L K p (put x j u) ∧ Claim L K p (put x j v) ∧
      Witness L (put x j u) i b ∧ Witness L (put x j v) i c ∧
      (b ≠ c ∨ axis b j = axis p.1 j) := by
  have t : Parallel L K p ∧ dist p.1 p.2 ≤ 5 := by
    unfold doubleSlot additional at doubled
    split at doubled
    · rename_i h; split at doubled
      · rename_i g; exact ⟨h,g.2⟩
      contradiction
    contradiction
  obtain ⟨x,u,v,n,r,s⟩ := t.1 j agr
  obtain ⟨i,h,m,k⟩ := joint cov w t.2 r s
  have ij : i ≠ j := fun e => by subst i; contradiction
  obtain ⟨_,_,b,a₁,a₂,a₃,a₄⟩ := m
  obtain ⟨_,_,c,c₁,c₂,c₃,c₄⟩ := k
  refine ⟨x,u,v,i,b,c,n,ij,r,s,⟨a₁,a₂,a₃,a₄⟩,⟨c₁,c₂,c₃,c₄⟩,?_⟩
  by_cases e : b = c
  · subst c
    right
    have f := owns p r j; have g := owns p s j
    have l := a₄ j ij; have q := c₄ j ij
    simp only [axis_put_self] at f g l q
    exact edge_unique _ _ u v n l q f g
  exact Or.inl e

end Ternary.Active.Refine.Foot.Offset.Dual
