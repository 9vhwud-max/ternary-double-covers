import Ternary.KestrelFrame
import Ternary.SoraCore

/-! Simultaneous sections on three named axes in the original list. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

abbrev Weight := Box 6 → Nat
abbrev Net := Letter → Letter → Letter → Nat
def ht (x : Box 6) (s : I) (u : Letter) := (axis x s).hit u
def front (s t j : I) (x : Box 6) := bit x s + bit x t + bit x j
def back (s t j : I) (x : Box 6) := pairs x - front s t j x
def mark (n k : Nat) := if n=k then 1 else 0
def rk (s t j : I) (k : Nat) : Weight := fun x => mark (back s t j x) k
def cell (L : List (Box 6)) (s t j : I) (u v w : Letter) (f : Weight) :=
  total L (fun x => ht x s u * (ht x t v * (ht x j w * f x)))

def count (L : List (Box 6)) (s t j : I) (k : Nat) (u v w : Letter) :=
  cell L s t j u v w (rk s t j k)

theorem hit_cases (x : Box 6) (s : I) (u : Letter) : ht x s u=0 ∨ ht x s u=1 := by
  unfold ht; cases axis x s <;> simp only [Side.hit] <;> split <;> simp

theorem hit_sum (x : Box 6) (s : I) : sum3 (ht x s) = 1+bit x s := side_mass _

theorem front_rot (s t j : I) : front s t j = front t j s := by
  funext x; unfold front; omega

theorem back_rot (s t j : I) : back s t j = back t j s := by
  funext x; unfold back; rw [front_rot s t j]

theorem cell_rot (L : List (Box 6)) (s t j : I) (u v w : Letter) (f : Weight) :
    cell L s t j u v w f = cell L t j s v w u f := by
  unfold cell; apply congrArg (total L); funext x
  rw [Nat.mul_left_comm (ht x s u), Nat.mul_left_comm (ht x s u)]

theorem count_rot (L : List (Box 6)) (s t j : I) (k : Nat) (u v w : Letter) :
    count L s t j k u v w = count L t j s k v w u := by
  unfold count rk; rw [back_rot s t j,cell_rot L s t j]

theorem cell_ge (L : List (Box 6)) (s t j : I) (u v w : Letter) (f : Weight) :
    cell L s t j u v w f ≤ cutFee L s u f := by
  apply total_le; intro x _
  rcases hit_cases x t v with h|h <;> rcases hit_cases x j w with g|g <;> simp [h,g]
  exact Nat.le_refl _

theorem cell_eq {f g : Weight}
    (e : ∀ x ∈ L, ht x s u=1 → ht x t v=1 → ht x j w=1 → f x=g x) :
    cell L s t j u v w f = cell L s t j u v w g := by
  apply Sora.same; intro x hx
  rcases hit_cases x s u with a|a
  · simp [a]
  rcases hit_cases x t v with b|b
  · simp [b]
  rcases hit_cases x j w with c|c
  · simp [c]
  rw [e x hx a b c]

theorem cell_le {f g : Weight}
    (e : ∀ x ∈ L, ht x s u=1 → ht x t v=1 → ht x j w=1 → f x≤g x) :
    cell L s t j u v w f ≤ cell L s t j u v w g := by
  apply total_le; intro x hx
  rcases hit_cases x s u with a|a
  · simp [a]
  rcases hit_cases x t v with b|b
  · simp [b]
  rcases hit_cases x j w with c|c
  · simp [c]
  simp only [a,b,c,Nat.one_mul]; exact e x hx a b c

theorem cell_add (L : List (Box 6)) (s t j : I) (u v w : Letter) (f g : Weight) :
    cell L s t j u v w (fun x => f x+g x) =
      cell L s t j u v w f + cell L s t j u v w g := by
  simp only [cell,Nat.mul_add,total_plus]

theorem cell_scale (L : List (Box 6)) (s t j : I) (u v w : Letter) (f : Weight) (k : Nat) :
    cell L s t j u v w (fun x => k*f x) = k * cell L s t j u v w f := by
  rw [cell,cell,← total_scale]
  apply congrArg (total L); funext x
  rw [Nat.mul_left_comm _ k, Nat.mul_left_comm (ht x t v) k,
    Nat.mul_left_comm (ht x s u) k]

end Ternary.Kestrel
