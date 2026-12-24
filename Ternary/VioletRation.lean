import Ternary.VioletCross

/-! Simultaneous totals and pointwise caps on each transversal. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

structure Ration (f : Letter → Nat) (n cap : Nat) : Prop where
  sum : f 0 + f 1 + f 2 = n
  le : ∀ v, f v ≤ cap

variable {L : List (Box 6)} {s t a b c i j : I} {u : Letter}

theorem ration (L : List (Box 6)) (s : I) (u : Letter) (t : I)
    (f : Probe) (g : Box 6 → Nat)
    (e : ∀ x, f x (pairs x - (bit x s + bit x t)) = g x) :
    Ration (fun v => inspect L s u t v f)
      (total L (fun x => (axis x s).hit u * ((1+bit x t)*g x)))
      (total L (fun x => (axis x s).hit u * g x)) := by
  constructor
  · simp only [inspect,e,← total_plus]
    apply congrArg (total L); funext x
    unfold bit
    rw [← side_mass, Nat.add_mul,Nat.add_mul,Nat.mul_add,Nat.mul_add]
  intro v
  simp only [inspect,e]
  apply total_le; intro x _
  apply Nat.mul_le_mul_left
  have w : (axis x t).hit v ≤ 1 := by cases axis x t <;> simp [Side.hit] <;> split <;> omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ w) (Nat.le_of_eq (Nat.one_mul _))

theorem Frame.atA (p : Frame L s u a b c i j) (f : Probe) (g : Price)
    (e : ∀ x, f x (bit x b+bit x c+bit x i+bit x j) =
      g (bit x a) (bit x b) (bit x c) (bit x i) (bit x j)) :
    Ration (fun v => inspect L s u a v f)
      (seven (fun a b c i j => (1+a)*g a b c i j)) (seven g) := by
  rw [← p.cost,← p.cost]
  apply ration; intro x
  rw [p.sep.mass,show bit x s + bit x a + bit x b + bit x c + bit x i + bit x j -
    (bit x s + bit x a) = bit x b + bit x c + bit x i + bit x j by omega]
  exact e x

theorem Frame.atC (p : Frame L s u a b c i j) (f : Probe) (g : Price)
    (e : ∀ x, f x (bit x a+bit x b+bit x i+bit x j) =
      g (bit x a) (bit x b) (bit x c) (bit x i) (bit x j)) :
    Ration (fun v => inspect L s u c v f)
      (seven (fun a b c i j => (1+c)*g a b c i j)) (seven g) := by
  rw [← p.cost,← p.cost]
  apply ration; intro x
  rw [p.sep.mass,show bit x s + bit x a + bit x b + bit x c + bit x i + bit x j -
    (bit x s + bit x c) = bit x a + bit x b + bit x i + bit x j by omega]
  exact e x

theorem Frame.atJ (p : Frame L s u a b c i j) (f : Probe) (g : Price)
    (e : ∀ x, f x (bit x a+bit x b+bit x c+bit x j) =
      g (bit x a) (bit x b) (bit x c) (bit x i) (bit x j)) :
    Ration (fun v => inspect L s u i v f)
      (seven (fun a b c i j => (1+i)*g a b c i j)) (seven g) := by
  rw [← p.cost,← p.cost]
  apply ration; intro x
  rw [p.sep.mass,show bit x s + bit x a + bit x b + bit x c + bit x i + bit x j -
    (bit x s + bit x i) = bit x a + bit x b + bit x c + bit x j by omega]
  exact e x

end Ternary.Violet
