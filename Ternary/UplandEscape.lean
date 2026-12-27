import Ternary.UplandFull

namespace Ternary.Upland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Active Active.Refine
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {x : Window d} {i : Fin d} {P Q : Window d → Prop}

/-! A test for arbitrary component sizes, localized to one exterior word. -/

section
theorem another_zero {j : Fin d} (hne : j≠i) (hf : field L j x % 2=0) :
    ∃ u, u≠axis x i ∧ field L j (put x i u) % 2=0 := by
  apply Classical.byContradiction
  intro hn
  have ht (u : Cut) :
      field L j (put x i u) % 2 = (if u=axis x i then 0 else 1) := by
    by_cases hu : u=axis x i
    · rw [hu,put_back,hf,ite_eq_left rfl]
    rw [ite_eq_right hu]
    have := show field L j (put x i u)%2 ≠ 0 from fun h => hn ⟨u,hu,h⟩
    omega
  have hh := field_line L x j i hne
  have := ht none
  have := ht (some 0)
  have := ht (some 1)
  have := ht (some 2)
  simp only [sum3] at hh
  have hc : axis x i=none ∨ axis x i=some 0 ∨ axis x i=some 1 ∨ axis x i=some 2 := by
    cases axis x i with
    | none => simp
    | some a =>
      rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> simp
  rcases hc with t|t|t|t <;> simp [t] at * <;> omega

/-- Each target activated on the line is absent at an exit where
another target is activated. Thus one common pairing cannot suffice. -/
theorem different (s : Critical L A P) (hi : A i) (hb : blocked L A P i x)
    {j : Fin d} (hj : rivals A i j) :
    ∃ u k, u ≠ axis x i ∧ k ≠ j ∧ rivals A i k ∧
      field L j (put x i u) % 2 = 0 ∧
      field L k x % 2 = 0 ∧ field L k (put x i u) % 2 = 1 := by
  have he (r) (hr : rivals A i r) : field L r x % 2 = 0 := by
    have ht : field L r x % 2 ≠ 1 := fun h => hb.1.2 ⟨r,hr,h⟩
    omega
  obtain ⟨u,hu,hg⟩ := another_zero hj.2 (he j hj)
  obtain ⟨k,hk,hv⟩ := (three_exits s hi hb hu).2
  exact ⟨u,k,hu,by intro e; subst k; omega,hk,hg,he k hk,hv⟩

def Stuck (L : List (Box d)) (A : Fin d → Prop) (i : Fin d) (x : Window d) :=
  count L x=0 ∧ field L i x % 2=1 ∧ ¬Lit L (rivals A i) x ∧
    ∀ u, u≠axis x i → Lit L (rivals A i) (put x i u)

theorem obstruction (h : Double L) (hm : L.length<2^d) :
    ∃ A P, Critical L A P ∧ 5≤width A ∧
      ∀ i, A i → ∃ x, P x ∧ Stuck L A i x := by
  obtain ⟨A,P,s⟩ := locked h hm
  refine ⟨A,P,s,wide h s.toScene,?_⟩
  intro i hi
  obtain ⟨x,hb⟩ := find_block h s hi
  exact ⟨x,hb.1.1,hb.2.1,sole s x hb.1,hb.1.2,fun _ hu => (three_exits s hi hb hu).2⟩

def fibre (A : Fin d → Prop) (x y : Window d) := ∀ i, ¬ A i → axis x i=axis y i

/-- No component-size bound. The escaping axis may depend on the
subset and its fixed exterior word. -/
theorem escape_test (h : Double L)
    (good : ∀ A : Fin d → Prop, 5≤width A →
      (∀ i j, A i → A j → component L i j=1) →
      ∀ v, ∃ i, A i ∧ ∀ x, fibre A v x → ¬Stuck L A i x) :
    2^d ≤ L.length := by
  apply Nat.le_of_not_lt
  intro hm
  obtain ⟨A,P,s,hw,hb⟩ := obstruction h hm
  obtain ⟨j,hj,_⟩ := cap h s.toScene
  obtain ⟨v,hv,_⟩ := hb j hj
  obtain ⟨i,hi,hn⟩ := good A hw (fun _ _ ha hc => same_component s ha hc) v
  obtain ⟨x,hx,ht⟩ := hb i hi
  exact hn x (fun _ hu => same_slice s hv hx hu) ht
end

end Ternary.Upland
