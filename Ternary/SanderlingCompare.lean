import Ternary.SanderlingConcentration

namespace Ternary.Sanderling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Merganser
variable {d a b r t k : Nat} {U V f g : Weight d}

/-! Specialisation to ambient and marked windows. -/

section
def uniform (d : Nat) : Weight d := fun _ => 1
def marked (B : Box d) (v : Window d) := if vol v B=1 then 1 else 0
def edge (s : Side) (x : Cut) := if overlap x s=1 then 1 else 0

theorem uniform_product (d : Nat) : Product (uniform d) := by
  induction d with
  | zero => trivial
  | succ n ih => exact ⟨fun _ => 1,uniform n,rfl,ih⟩

theorem uniform_mass (d : Nat) : mass (uniform d)=4^d := by
  unfold mass uniform
  rw [census_const,Nat.one_mul]

theorem flat (f : Weight d) : acc (uniform d) f=census 1 1 f := by
  simp [acc,uniform]

theorem factor_mark (B : Box (d+1)) :
    marked B = lift (edge B.1) (marked B.2) := by
  funext x
  have aux (i j : Nat) (h : i=0 ∨ i=1 ∨ i=2) :
      (if i*j=1 then 1 else 0) = (if i=1 then 1 else 0)*(if j=1 then 1 else 0) := by
    rcases h with rfl|rfl|rfl <;> simp <;> omega
  exact aux _ (vol x.2 B.2) (overlap_cases x.1 B.1)

theorem edge_two (s : Side) : total four (edge s)=2 := by
  cases s with
  | one x => revert x; decide
  | omitOne x => revert x; decide

theorem mark_product (B : Box d) : Product (marked B) ∧ mass (marked B)=2^d := by
  induction d with
  | zero => exact ⟨by trivial,by rfl⟩
  | succ n ih =>
    obtain ⟨h,hv⟩ := ih B.2
    refine ⟨⟨edge B.1,marked B.2,factor_mark B,h⟩,?_⟩
    rw [factor_mark,row_mass,edge_two,hv,Nat.pow_succ,Nat.mul_comm]

theorem ambient (hf : Lip f) (ha : 0<a) (hd : d≤a^2*k) :
    2^k*census 1 1 (tail (2*a*(k+1)) (uniform d) f)≤4^d := by
  have := concentration (uniform_product d)
    (by rw [uniform_mass]; exact Nat.pow_pos (by decide)) hf ha hd
  rwa [flat,uniform_mass] at this

theorem conditional (hf : Lip f) (ha : 0<a) (hd : d≤a^2*k) (B : Box d) :
    2^k*acc (marked B) (tail (2*a*(k+1)) (marked B) f)≤2^d := by
  obtain ⟨hu,he⟩ := mark_product B
  have := concentration hu (by rw [he]; exact Nat.pow_pos (by decide)) hf ha hd
  rwa [he] at this
end

/-! A bad mean gives a tail throughout the one-step shadow, or an atypical mark. -/

section
def close (t : Nat) (f : Weight d) (B : Box d) :=
  gap (acc (uniform d) f * mass (marked B)) (acc (marked B) f * mass (uniform d)) ≤
    t*mass (uniform d)*mass (marked B)

instance (t : Nat) (f : Weight d) (B : Box d) : Decidable (close t f B) := by
  unfold close; infer_instance

theorem compare {x y u v z : Nat} (hx : gap (u*z) x≤(t+1)*u) (hy : gap (v*z) y≤t*v) :
    gap (x*v) (y*u) ≤ (2*t+1)*u*v := by
  have h1 : x≤u*z+(t+1)*u ∧ u*z≤x+(t+1)*u := by unfold gap at hx; omega
  have h2 : y≤v*z+t*v ∧ v*z≤y+t*v := by unfold gap at hy; omega
  have := Nat.mul_le_mul_right v h1.1
  have := Nat.mul_le_mul_right v h1.2
  have := Nat.mul_le_mul_right u h2.1
  have := Nat.mul_le_mul_right u h2.2
  have hv : x*v ≤ y*u+(2*t+1)*u*v ∧ y*u ≤ x*v+(2*t+1)*u*v := by grind
  unfold gap; omega

theorem retreat {x : Window d} {i : Fin d} (hf : Lip f)
    (hu : spread U f (put x i none) ≤ t*mass U) :
    spread U f x ≤ (t+1)*mass U := by
  have h : f x≤f (put x i none)+1 ∧ f (put x i none)≤f x+1 := by
    have := hf x i none
    unfold gap at *
    omega
  have := Nat.mul_le_mul_left (mass U) h.1
  have := Nat.mul_le_mul_left (mass U) h.2
  simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at *
  unfold spread gap at *
  omega

theorem either {x : Window d} {B : Box d} (hf : Lip f)
    (h : ¬close (2*t+1) f B) :
    (0<tail t (uniform d) f x ∧ ∀ i, 0<tail t (uniform d) f (put x i none))
      ∨ 0<tail t (marked B) f x := by
  by_cases hb : t*mass (marked B)<spread (marked B) f x
  · right; simp [tail,hb]
  left
  have hu : (t+1)*mass (uniform d)<spread (uniform d) f x := by
    apply Nat.lt_of_not_ge
    intro he
    exact h (compare he (Nat.le_of_not_lt hb))
  constructor
  · unfold tail
    have : t*mass (uniform d) ≤ (t+1)*mass (uniform d) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    split <;> omega
  · intro i
    unfold tail
    split
    · decide
    · next ht => exact (Nat.not_le_of_lt hu (retreat hf (Nat.le_of_not_lt ht))).elim
end

end Ternary.Sanderling
