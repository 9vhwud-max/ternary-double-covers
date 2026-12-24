import Ternary.KestrelAxis

/-! Incidence sums, with a saturation rule for all 27 fibres. -/
namespace Ternary.Kestrel
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Violet Willow
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t j a b c : I} {u v w : Letter} {o : I → Letter} {q : Bool}

def surface (f : Letter → Letter → Nat) := sum3 (fun u => sum3 (f u))
def cube (f : Net) := sum3 (fun u => surface (f u))
theorem sum_plus (f g : Letter → Nat) :
    sum3 (fun i => f i+g i) = sum3 f + sum3 g := by simp only [sum3]; omega
theorem sum_mul (f : Letter → Nat) (r : Nat) :
    sum3 (fun i => r*f i) = r*sum3 f := by simp only [sum3,Nat.mul_add]
theorem sum_right (f : Letter → Nat) (r : Nat) :
    sum3 (fun i => f i*r) = sum3 f*r := by simp only [sum3,Nat.add_mul]
theorem sum_bound {f g : Letter → Nat} (p : ∀ i, f i ≤ g i) : sum3 f ≤ sum3 g :=
  Nat.add_le_add (Nat.add_le_add (p _) (p _)) (p _)
theorem sum_eq_cap {f g : Letter → Nat} (p : ∀ i, f i ≤ g i) (e : sum3 f = sum3 g)
    (u : Letter) : f u=g u := by
  have := p 0; have := p 1; have := p 2; unfold sum3 at e
  rcases three_letters u with rfl|rfl|rfl <;> omega

theorem cube_add (f g : Net) : cube (fun i j k => f i j k + g i j k) = cube f + cube g := by
  simp only [cube,surface,sum_plus]
theorem cube_mul (f : Net) (r : Nat) : cube (fun i j k => r*f i j k) = r*cube f := by
  simp only [cube,surface,sum_mul]
theorem cube_const (r : Nat) : cube (fun _ _ _ => r) = 27*r := by
  simp only [cube,surface,sum3]; omega
theorem cube_le {f g : Net} (p : ∀ i j k, f i j k ≤ g i j k) : cube f ≤ cube g :=
  sum_bound (fun i => sum_bound (fun j => sum_bound (p i j)))
theorem cube_cap {f g : Net} (p : ∀ i j k, f i j k ≤ g i j k) (h : cube f = cube g)
    (u v w : Letter) : f u v w = g u v w := by
  have d (i j) := sum_bound (p i j)
  have y (i) := sum_bound (d i)
  exact sum_eq_cap (p u v) (sum_eq_cap (d u) (sum_eq_cap y h u) v) w

theorem cube_tot (L : List (Box 6)) (f : Letter → Letter → Letter → Weight) :
    cube (fun i j k => total L (f i j k)) =
      total L (fun x => cube (fun i j k => f i j k x)) := by
  simp only [cube,surface,Sora.sum3tot]

theorem cube_cell (L : List (Box 6)) (s t j : I) (f : Weight) :
    cube (fun u v w => cell L s t j u v w f) =
      total L (fun x => 2^front s t j x * f x) := by
  unfold cell; rw [cube_tot]
  apply congrArg (total L); funext x
  simp only [cube,surface,sum_mul,sum_right,hit_sum,front_pow,Nat.mul_assoc]

theorem plane_cell (L : List (Box 6)) (s t j : I) (u : Letter) (f : Weight) :
    surface (fun v w => cell L s t j u v w f) =
      cutFee L s u (fun x => (1+bit x t)*((1+bit x j)*f x)) := by
  unfold surface cell
  simp only [Sora.sum3tot,sum_mul,sum_right,hit_sum]; rfl

theorem cap_total {f g : Weight} (L : List (Box 6))
    (p : ∀ x ∈ L, f x ≤ g x) : total L f ≤ total L g := total_le _ _ _ p

theorem term_cell {x : Box 6} (d : x ∈ L)
    (a : ht x s u=1) (b : ht x t v=1) (c : ht x j w=1) (f : Weight) :
    f x ≤ cell L s t j u v w f := by
  unfold cell
  have k := Sora.term d (fun x => ht x s u * (ht x t v * (ht x j w * f x)))
  simpa only [a,b,c,Nat.one_mul] using k

end Ternary.Kestrel
