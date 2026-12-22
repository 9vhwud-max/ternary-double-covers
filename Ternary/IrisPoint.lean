import Ternary.IrisPointRow

/-! An upper bound on all ordered common marks, penalizing different pair supports. -/
namespace Ternary.IrisPoint
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode Beacon HaloClip
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+3))}

def both {α : Type} (L : List α) (f : α → α → Nat) := total L (fun b => total L (f b))

private theorem swap {α : Type} (L K : List α) (f : α → α → Nat) :
    total L (fun b => total K (f b)) = total K (fun c => total L (fun b => f b c)) := by
  induction L with
  | nil => simp [total_const]
  | cons b L ih => simp only [total_cons,total_plus,ih]

private theorem pay {α : Type} (L : List α) (f g : α → α → Nat)
    (p : ∀ b c, 32 * f b c ≤ g b c + g c b) : 16 * both L f ≤ both L g := by
  have t : 32 * both L f ≤ both L g + both L g := by
    unfold both
    conv => rhs; rhs; rw [swap L L g]
    rw [←total_scale,←total_plus]
    apply total_le;intro b _
    rw [←total_scale,←total_plus]
    exact total_le _ _ _ (fun c _ => p b c)
  omega

def allowance (A M : List (Box (d+3))) :=
  total (slots A M) (fun b => rate b * width (base b))

def tailSum (A M : List (Box (d+3))) (f : Box d → Box d → Nat) :=
  both (slots A M) (fun b c => f (base b) (base c))

theorem actual (A M : List (Box (d+3))) :
    tailSum A M jointSize = overlapMass A M := by
  have f (g : Box d → Nat) :
      total (slots A M) (fun b => g (base b)) = total ((A++M).map tail) g := by
    rw [slotTotal]
    simp [base,total,Function.comp_def]
  unfold tailSum both overlapMass
  simp only [f]
  exact f (fun b => total ((A++M).map tail) (jointSize b))

theorem upper (h : Mixed A M) :
    16 * tailSum A M (fun b c => factor b c * jointSize b c) ≤ 54 * allowance A M := by
  let g := fun b c : Slot d => rate b * (price c * contact (base b) (base c))
  have t : both (slots A M) g = 54 * allowance A M := by
    unfold both allowance g
    simp only [total_scale,row h]
    rw [←total_scale]
    apply congrArg (total (slots A M));funext b;ac_rfl
  rw [←t]
  exact pay (slots A M) _ g (fun b c => pairPrice _ _ (exactRate b) (exactRate c))

private theorem extend (A M : List (Box (d+3))) {f g : Box d → Box d → Nat}
    (p : ∀ b c, f b c ≤ g b c) : tailSum A M f ≤ tailSum A M g := by
  apply total_le;intro b _
  exact total_le _ _ _ (fun c _ => p (base b) (base c))

theorem plain (h : Mixed A M) : 16 * overlapMass A M ≤ 54 * allowance A M := by
  rw [←actual]
  apply Nat.le_trans _ (upper h)
  apply Nat.mul_le_mul_left
  apply extend;intro b c
  exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

def close (A M : List (Box (d+3))) (r : Nat) :=
  tailSum A M (fun b c => if radius b c < r then jointSize b c else 0)

/-- Only pairs with fewer than 2r disagreements in pair support need
to be paid at full cost. All others have a common exponential discount. -/
theorem splitBound (h : Mixed A M) (r : Nat) :
    16 * (3^r * overlapMass A M) + 16 * close A M r ≤
      54 * allowance A M + 16 * (3^r * close A M r) := by
  have f (b c : Box d) : 3^r*jointSize b c+(if radius b c < r then jointSize b c else 0) ≤
      factor b c * jointSize b c+3^r*(if radius b c < r then jointSize b c else 0) := by
    split
    · have := Nat.le_mul_of_pos_left (jointSize b c)
        (show 0 < factor b c from Nat.pow_pos (by decide))
      omega
    next n =>
      simp only [Nat.mul_zero,Nat.add_zero]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have t := extend A M f
  rw [←actual]
  have u := upper h
  unfold tailSum both at t u
  unfold close tailSum both
  simp only [total_plus,total_scale] at t u ⊢
  omega

theorem full (lo : Floor (d+2)) (h : Mixed A M) (r : Nat)
    (budget : 54 * allowance A M + 16 * (3^r * close A M r) <
      16 * (3^r * ((A.length + M.length)^2 + 3*d)) + 16 * close A M r) :
    8*2^d ≤ A.length + M.length := by
  apply HaloClip.sparse lo h
  apply Nat.lt_of_not_ge;intro u
  have t := Nat.mul_le_mul_left (3^r) u
  rw [Nat.pow_two] at budget
  have := splitBound h r
  omega

end Ternary.IrisPoint
