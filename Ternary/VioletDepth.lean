import Ternary.VioletBoth

/-! Counting all three parallel sections and the complementary singleton sides. -/
namespace Ternary.Violet
open Lower Chart Joint Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {L : List (Box 6)} {s t r b c i j : I} {u : Letter}

def depth (L : List (Box 6)) (j : I) := (restrictList L j 0).length+
    (restrictList L j 1).length+(restrictList L j 2).length

def short (L : List (Box 6)) (j : I) := total L (fun x => 1-bit x j)

theorem depth_eq (L : List (Box 6)) (s : I) :
    depth L s = total L (fun x => 1 + bit x s) := by
  have p (u : Letter) : (restrictList L s u).length = total L (fun x => (axis x s).hit u) := by
    have g := restrict_total L s u (fun _ => 1)
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using g
  simp only [depth,p,← total_plus,side_mass,bit]

theorem depth_short (L : List (Box 6)) (s : I) :
    depth L s + short L s = 2*L.length := by
  rw [depth_eq,short,← total_plus,← total_const]
  apply congrArg (total L); funext x
  unfold bit
  cases axis x s <;> rfl

theorem depth_min (h : Double L) (t : I) :
    123 ≤ depth L t ∧ (depth L t=123 ↔ Full L t) := by
  have l (v : Letter) := five_exact.2 _ (restrict_double h t v)
  have := l 0; have := l 1; have := l 2
  unfold depth
  refine ⟨by omega,?_,?_⟩
  · intro g v
    unfold Minimum
    rcases three_letters v with rfl|rfl|rfl <;> omega
  · intro g
    rw [show (restrictList L t 0).length=41 from g 0,
        show (restrictList L t 1).length=41 from g 1,
        show (restrictList L t 2).length=41 from g 2]

theorem quiet_depth (h : Double L) (n : ¬Ready L t) : 126 ≤ depth L t := by
  have l (v : Letter) : 42 ≤ (restrictList L t v).length := by
    have := five_exact.2 _ (restrict_double h t v)
    have e : (restrictList L t v).length ≠ 41 := fun a => n ⟨v,a⟩
    omega
  have := l 0; have := l 1; have := l 2
  unfold depth; omega

end Ternary.Violet
