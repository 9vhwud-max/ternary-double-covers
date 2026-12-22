import Ternary.IrisPoint

/-! Incompatible tails are not free: they can consume capacity in one direction. -/
namespace Ternary.IrisPoint
open Lower Chart DawnMix EmberPattern FlarePick GaleTie SupportCode Beacon HaloClip
set_option maxHeartbeats 2300000
variable {d : Nat} {A M : List (Box (d+3))}

def debit (b c : Slot d) := rate b * (price c * contact (base b) (base c))
def dead (b c : Slot d) := if jointSize (base b) (base c) = 0 then debit b c else 0
def waste (A M : List (Box (d+3))) := both (slots A M) dead

private theorem symSum {α : Type} (L K : List α) (f : α → α → Nat) :
    total L (fun b => total K (fun c => f c b)) = total K (fun b => total L (f b)) := by
  induction L with
  | nil => simp [total_const]
  | cons b L ih => simp only [total_cons,total_plus,ih]

private theorem sharp {α : Type} (L : List α) (f g w : α → α → Nat)
    (p : ∀ b c, 32 * f b c + (w b c + w c b) ≤ g b c + g c b) :
    16 * both L f + both L w ≤ both L g := by
  have t := total_le L _ _ (fun b _ => total_le L _ _ (fun c _ => p b c))
  simp only [total_plus,total_scale] at t
  rw [symSum L L g,symSum L L w] at t
  unfold both;omega

theorem corrected (h : Mixed A M) :
    16 * tailSum A M (fun b c => factor b c * jointSize b c) + waste A M ≤
      54 * allowance A M := by
  have t : both (slots A M) debit = 54 * allowance A M := by
    unfold both allowance debit
    simp only [total_scale,row h]
    rw [←total_scale]
    apply congrArg (total (slots A M));funext b;ac_rfl
  rw [←t]
  unfold waste tailSum
  apply sharp
  intro b c
  have e : jointSize (base c) (base b) = jointSize (base b) (base c) := by
    apply congrArg (census 1 1);funext u;exact Nat.mul_comm _ _
  by_cases z : jointSize (base b) (base c) = 0
  · simp [dead,e,z]
  simp only [dead,e,ite_eq_right z,Nat.add_zero]
  exact pairPrice _ _ (exactRate b) (exactRate c)

theorem refined (h : Mixed A M) (r : Nat) :
    16 * (3^r * overlapMass A M) + 16 * close A M r + waste A M ≤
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
  have t := total_le (slots A M) _ _ (fun b _ =>
    total_le (slots A M) _ _ (fun c _ => f (base b) (base c)))
  rw [←actual]
  have u := corrected h
  unfold tailSum both at u
  unfold close tailSum both
  simp only [total_plus,total_scale] at t u ⊢
  omega

theorem correctedFull (lo : Floor (d+2)) (h : Mixed A M) (r : Nat)
    (budget : 54 * allowance A M + 16 * (3^r * close A M r) <
      16 * (3^r * ((A.length + M.length)^2 + 3*d)) + 16 * close A M r + waste A M) :
    8*2^d ≤ A.length + M.length := by
  apply HaloClip.sparse lo h
  apply Nat.lt_of_not_ge;intro u
  have t := Nat.mul_le_mul_left (3^r) u
  rw [Nat.pow_two] at budget
  have := refined h r
  omega

end Ternary.IrisPoint
