import Ternary.TealTails
import Ternary.Cascade

namespace Ternary.Upland
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Active Active.Refine
variable {d : Nat} {L : List (Box d)} {A B : Fin d → Prop}
  {x : Window d} {i : Fin d} {P Q : Window d → Prop}

/-! A deficient support minimal in two different sizes. -/

section
noncomputable def mark (P : Window d → Prop) (x : Window d) : Nat := by
  classical exact if P x then 1 else 0
noncomputable def cells (P : Window d → Prop) := census 1 1 (mark P)
noncomputable def bill (L : List (Box d)) (P : Window d → Prop) :=
  subtotal (mark P) (count L)
noncomputable def width (A : Fin d → Prop) : Nat := by
  classical exact sumI (fun i => if A i then 1 else 0)

def Lit (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  ∃ i, A i ∧ field L i x % 2 = 1

def ClosedOn (L : List (Box d)) (A : Fin d → Prop) (P : Window d → Prop) :=
  ∀ i, A i → ∀ x, field L i x % 2 = 1 → ∀ u, P x → P (put x i u)

structure Scene (L : List (Box d)) (A : Fin d → Prop) (P : Window d → Prop) : Prop where
  lit : ∀ x, P x → Lit L A x
  links : ClosedOn L A P
  shortfall : bill L P < cells P

/-- Minimize directions first, then minimize the number of windows.
No order or rank is imposed on the directions. -/
structure Critical (L : List (Box d)) (A : Fin d → Prop) (P : Window d → Prop)
    : Prop extends Scene L A P where
  least : ∀ B Q, Scene L B Q → width A ≤ width B
  tight : ∀ Q, Scene L A Q → cells P ≤ cells Q

theorem minimum (R : Nat → Prop) (h : ∃ n, R n) :
    ∃ n, R n ∧ ∀ j, R j → n ≤ j := by
  obtain ⟨n,h⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases he : ∃ j, R j ∧ j<n
    · obtain ⟨j,hj,hl⟩ := he
      exact ih j hl hj
    exact ⟨n,h,fun j hj => Nat.le_of_not_lt (fun t => he ⟨j,hj,t⟩)⟩

theorem refine_scene (s : Scene L A P) :
    ∃ B Q, Critical L B Q := by
  obtain ⟨n,⟨B,R,r,rfl⟩,lo⟩ :=
    minimum (fun n => ∃ B R, Scene L B R ∧ width B=n) ⟨_,A,P,s,rfl⟩
  obtain ⟨m,⟨Q,t,rfl⟩,hi⟩ :=
    minimum (fun n => ∃ Q, Scene L B Q ∧ cells Q=n) ⟨_,R,r,rfl⟩
  exact ⟨B,Q,t,fun C S z => lo _ ⟨C,S,z,rfl⟩,fun S z => hi _ ⟨S,z,rfl⟩⟩

theorem initial (h : Double L) (hm : L.length < 2^d) :
    Scene L (fun _ => True) (Lit L (fun _ => True)) := by
  classical
  refine ⟨fun _ hx => hx,?_,?_⟩
  · intro i hi x hx u _
    exact ⟨i,hi,by rw [field_self,hx]⟩
  let P := Lit L (fun _ => True)
  have hu (v : Window d) : mark P v * count L v + 1 ≤ count L v + mark P v := by
    by_cases hv : P v
    · simp [mark,hv]
    have hc : count L v % 4 + 2*carry L v = 2 := carry_formula h v
    rw [no_field v (fun ⟨i,hi⟩ => hv ⟨i,trivial,hi⟩)] at hc
    simp only [mark,ite_eq_right hv,Nat.zero_mul,Nat.zero_add,Nat.add_zero]
    omega
  have ht := census_mono 1 1 hu
  rw [census_add,census_add,census_count,census_const] at ht
  change bill L P + 1*4^d ≤ 2^d * L.length + cells P at ht
  have hl := Nat.mul_lt_mul_of_pos_left hm (show 0<2^d from Nat.pow_pos (by decide))
  rw [←Nat.mul_pow] at hl
  change 2^d * L.length < 4^d at hl
  change bill L P < cells P
  omega

theorem locked (h : Double L) (hm : L.length < 2^d) : ∃ A P, Critical L A P :=
  refine_scene (initial h hm)
end

/-! An internal band of at least five reachable directions. -/

section
theorem closed_eq (h : ClosedOn L A P) (hi : A i)
    (hg : field L i x % 2 = 1) (u : Cut) :
    P (put x i u) ↔ P x := by
  refine ⟨fun hp => ?_,h i hi x hg u⟩
  have hq := h i hi (put x i u) (by rw [field_self,hg]) (axis x i) hp
  rwa [put_twice,put_back] at hq

theorem cap (h : Double L) (s : Scene L A P) :
    ∃ i, A i ∧ 5≤sumI (Cascade.band L A i) := by
  classical
  apply Classical.byContradiction
  intro hn
  have hw (i) (hi : A i) : sumI (Cascade.band L A i) ≤ 3+1 :=
    Nat.le_of_not_lt (fun t => hn ⟨i,hi,t⟩)
  have hp := Cascade.pay h A (mark P) (fun i hi x hg u => by
    unfold mark; rw [closed_eq s.links hi hg u]) hw
  have he : (fun x => mark P x * Cascade.active L A x) = mark P := by
    funext v
    by_cases hv : P v
    · have ht : ∃ i, A i ∧ field L i v % 2 = 1 := s.lit v hv
      simp [Cascade.active,ht]
    simp [mark,hv]
  rw [he] at hp
  have hc (v : Window d) :
      mark P v + mark P v * occupied L v ≤
      mark P v * emptyAt L v + mark P v * count L v := by
    by_cases hv : P v
    · have he : count L v % 4 + 2*carry L v = 2 := carry_formula h v
      simp only [mark,ite_eq_left hv,Nat.one_mul,occupied,emptyAt]
      split <;> omega
    simp [mark,hv]
  have ht := census_mono 1 1 hc
  rw [census_add,census_add] at ht
  have hu := s.shortfall
  unfold subtotal at hp
  unfold bill cells subtotal at hu
  omega

theorem wide (h : Double L) (s : Scene L A P) : 5≤width A := by
  classical
  obtain ⟨i,_,hi⟩ := cap h s
  apply Nat.le_trans hi
  unfold width
  apply sumI_mono
  intro j
  unfold Cascade.band component
  by_cases hj : A j
  · rw [ite_eq_left hj,ite_eq_left hj]; split <;> omega
  · simp [hj]

theorem single_cost (f : Window d → Nat) (v : Window d) :
    f v ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [census]
    apply Nat.le_trans _ (ih _ v.2)
    simp only [Nat.one_mul]
    have hv : v.1=none ∨ v.1=some 0 ∨ v.1=some 1 ∨ v.1=some 2 := by
      cases h : v.1 with
      | none => simp
      | some k => have : k=0 ∨ k=1 ∨ k=2 := by omega
                  simpa using this
    change f (v.1,v.2) ≤ _
    rcases hv with t|t|t|t <;> rw [t] <;> omega

theorem present (hp : P x) : 0<cells P := by
  classical
  exact Nat.lt_of_lt_of_le (show 0<mark P x by simp [mark,hp]) (single_cost _ _)
end

end Ternary.Upland
