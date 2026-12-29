import Ternary.OchrewingBridge

/-! Two varying rows allow a full letter projection and force the exact active price. -/
namespace Ternary.Ochrewing
open Lower Chart
set_option maxHeartbeats 3410000
set_option maxRecDepth 4096

open Greylag Rosella
open scoped Classical
variable {I : Type} {B : Pool I} {i j k : I}
theorem carry (a : Three B i) (p : Pin B i) (z : diffsum B i j≤2) :
    ∃ u : Fin 3, All B i j (some u) := by
  unfold diffsum at z
  by_cases h : Rosella.flag B i j none=0
  · have m : ∃ v, Rosella.flag B i j (some v)=0 := by
      unfold Greylag.four at z
      exact if t : Rosella.flag B i j (some 0)=0 then ⟨0,t⟩ else
        if y : Rosella.flag B i j (some 1)=0 then ⟨1,y⟩ else ⟨2,by omega⟩
    obtain ⟨v,m⟩ := m
    exact star_letter a p v m h
  let f : Cut → Nat := fun u => if u=none then 0 else Rosella.flag B i j u
  have m : Greylag.four f≤1 := by
    simp only [Greylag.four,f,reduceCtorEq,↓reduceIte] at z ⊢
    omega
  obtain ⟨u,q⟩ := single_flag f m
  exact ⟨u,two_letters a u (fun v e => by simpa [f] using q v e)⟩

theorem rich (a : Three B i) (p : Pin B i)
    (b : Three B j) (q : Pin B j) (z : diffsum B i j≤2) :
    ∃ u : Fin 3, Three (Branch B i (some u)) j ∧ Pin (Branch B i (some u)) j := by
  obtain ⟨u,m⟩ := carry a p z
  refine ⟨u,?_,?_⟩
  · intro t
    obtain ⟨x,h,s⟩ := b t
    obtain ⟨c,g,w⟩ := m x h
    exact ⟨c,g,w.trans s⟩
  obtain ⟨x,h,t,s⟩ := q
  obtain ⟨c,g,w⟩ := m x h
  exact ⟨c,g,t,w.trans s⟩

theorem fixed (a : Three B i) (b : Three B j) {f : Cut → Nat}
    (p : ∀ u, 1+Rosella.flag B i j u≤f u) (t : Greylag.four f≤6) :
    diffsum B i j≤2 ∧ ∀ u, f u=1+Rosella.flag B i j u := by
  have z := four_mono p
  rw [four_add] at z
  have y := tri_diffs a b
  unfold diffsum at *
  have w : Greylag.four (fun _ => 1)=4 := rfl
  refine ⟨by omega,?_⟩
  intro u
  apply Nat.le_antisymm _ (p u)
  apply Nat.le_of_not_gt
  intro h
  have v := extra _ _ p h
  rw [four_add] at v
  omega

end Ternary.Ochrewing
