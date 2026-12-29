import Ternary.OchrewingCarry

/-! Seven units are necessary in the four children for joint variation. -/
namespace Ternary.Ochrewing
open Lower Chart
set_option maxHeartbeats 3410000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : Pool I} {i j k : I}
theorem busy (a : Three B i) (g : Varies B j) :
    5≤span B i+diffsum B i j := by
  rw [tri_span a]
  by_cases h : Pin B i
  · rw [yes h]
    have := mixed_diffs a g
    omega
  have := pure_diffs a h g
  omega

/-- The same four prices pay the two distinct variation bills,
and their doubled values also fund the next layer. -/
theorem triple (a : Three B i) (p : Pin B i) (b : Three B j)
    (c : Three B k) {f : Cut → Nat}
    (x : ∀ u, 1+Rosella.flag B i j u≤f u)
    (y : ∀ u, 1+Rosella.flag B i k u≤f u)
    (v : ∀ u, span (Branch B i u) j+diffsum (Branch B i u) j k≤2*f u) :
    7≤Greylag.four f := by
  apply Nat.le_of_not_gt
  intro l
  obtain ⟨z,r⟩ := fixed a b x (by omega)
  have t := (fixed a c y (by omega)).2
  obtain ⟨u,m⟩ := carry a p z
  have h : Three (Branch B i (some u)) j := by
    intro w
    obtain ⟨x,hx,t⟩ := b w
    obtain ⟨y,hy,s⟩ := m x hx
    exact ⟨y,hy,s.trans t⟩
  have w : Rosella.flag B i j (some u)=1 := yes (tri_var h)
  have j2 := r (some u)
  rw [w] at j2
  have n : Varies (Branch B i (some u)) k := by
    apply Classical.byContradiction
    intro g
    have := t (some u)
    have z : Rosella.flag B i k (some u)=0 := no g
    omega
  have g := v (some u)
  have := busy h n
  omega

end Ternary.Ochrewing
