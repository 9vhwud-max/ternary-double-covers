import Ternary.UplandWidth

namespace Ternary.Upland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Active Active.Refine
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {x : Window d} {i : Fin d} {P Q : Window d → Prop}

/-! A connected witness on one common slice. -/

section
def part (P Q : Window d → Prop) (x : Window d) := P x ∧ Q x
def away (P Q : Window d → Prop) (x : Window d) := P x ∧ ¬Q x

theorem separate (P Q : Window d → Prop) (v : Window d) :
    mark P v=mark (part P Q) v+mark (away P Q) v := by
  classical
  by_cases h : Q v <;> simp [mark,part,away,h]

theorem pieces (L : List (Box d)) (P Q : Window d → Prop) :
    cells P = cells (part P Q) + cells (away P Q) ∧
    bill L P = bill L (part P Q) + bill L (away P Q) := by
  unfold cells bill subtotal
  constructor
  · rw [←census_add]; exact congrArg _ (funext (separate P Q))
  · rw [←census_add]; apply congrArg (census 1 1)
    funext v
    rw [separate P Q,Nat.add_mul]

/-- Any Boolean property invariant on the selected lines is constant. -/
theorem inseparable (s : Critical L A P)
    (hq : ∀ i, A i → ∀ x, P x → field L i x % 2 = 1 → ∀ u, Q (put x i u) ↔ Q x)
    {y : Window d} (hx : P x) (hy : P y) (he : Q x) : Q y := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨hv,hb⟩ := pieces L P Q
  have hf := present (P:=part P Q) (x:=x) ⟨hx,he⟩
  have hg := present (P:=away P Q) (x:=y) ⟨hy,hn⟩
  have hs := s.shortfall
  by_cases h1 : bill L (part P Q)<cells (part P Q)
  · have ht : Scene L A (part P Q) :=
      ⟨fun v p => s.lit v p.1,
       fun i a v t u p => ⟨s.links i a v t u p.1,(hq i a v p.1 t u).mpr p.2⟩,h1⟩
    have := s.tight _ ht
    omega
  have ht : Scene L A (away P Q) :=
    ⟨fun v p => s.lit v p.1,
     fun i a v t u p => ⟨s.links i a v t u p.1,fun h => p.2 ((hq i a v p.1 t u).mp h)⟩,
     by omega⟩
  have := s.tight _ ht
  omega

theorem same_slice (s : Critical L A P) {y : Window d} (hx : P x) (hy : P y)
    (hi : ¬ A i) : axis x i = axis y i := by
  refine inseparable (Q:=fun v => axis x i = axis v i) s ?_ hx hy rfl
  intro j hj v _ _ u
  rw [axis_put_other _ j i _ (fun h => hi (h ▸ hj))]
end

end Ternary.Upland
