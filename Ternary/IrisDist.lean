import Ternary.HaloClipVariance
import Ternary.BeaconPrice

/-! A capacity bound for the entire distribution of singleton conflicts.
Each binary support has its own budget, with no simplicity assumptions. -/
namespace Ternary.IrisDist
open Lower Chart DawnMix EmberPattern SupportCode Beacon
set_option maxHeartbeats 2800000
variable {d P : Nat} {L : List (Box d)}

def clash : Side → Side → Bool
  | .one i, .one j => i != j
  | _, _ => false

def expand : Side → Side → Nat
  | .one _, .omitOne _ => 2
  | _, _ => 1

def multiplier : {d : Nat} → Box d → Box d → Nat
  | 0, _, _ => 1
  | _+1, b, c => expand b.1 c.1 * multiplier b.2 c.2

theorem positive (b c : Box d) : 1 ≤ multiplier b c := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    have k : 1 ≤ expand b.1 c.1 := by cases b.1 <;> cases c.1 <;> simp [expand]
    exact Nat.mul_le_mul k (ih b.2 c.2)

def profile : {d : Nat} → Box d → Box d → Mask d
  | 0, _, _ => ()
  | _+1, b, c => (clash b.1 c.1,profile b.2 c.2)

/-- Sum an arbitrary price on all subsets of singleton coordinates. -/
def menu : {d : Nat} → Box d → (Mask d → Nat) → Nat
  | 0, _, g => g ()
  | _+1, b, g =>
    menu b.2 (fun w => g (false,w)) +
      match b.1 with
      | .one _ => menu b.2 (fun w => g (true,w))
      | .omitOne _ => 0

def cap (L : List (Box d)) (P : Nat) := ∀ x, tally L x ≤ P

private theorem child {L : List (Box (d+1))} (h : cap L P) (i : I) : cap (face i L) P := by
  intro t
  rw [faceMass];exact h _

private def price (s : Side) (a b : Nat) (i : I) : Nat :=
  match s with
  | .one j => if i=j then 2*a else b
  | .omitOne j => if i=j then 0 else a

private theorem single (s t : Side) (a b : Nat) :
    expand s t * overlapSize s t * (if clash s t then b else a) ≤
      tri (fun i => t.hit i * price s a b i) := by
  cases s with
  | one i | omitOne i =>
    cases t with
    | one j | omitOne j =>
      rcases (show i=0 ∨ i=1 ∨ i=2 by revert i;decide) with rfl|rfl|rfl <;>
      rcases (show j=0 ∨ j=1 ∨ j=2 by revert j;decide) with rfl|rfl|rfl <;>
      simp +decide [tri,price,expand,Side.hit,overlapSize,overlap,Active.sum4,sum3] <;> omega

private theorem faces (L : List (Box (d+1))) (f : Box d → Nat) (i : I) :
    total L (fun c => c.1.hit i * f c.2) = total (face i L) f := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    have z : c.1.hit i = 0 ∨ c.1.hit i = 1 := by
      cases c.1 with
      | one v | omitOne v => clear ih; revert v i;decide
    rcases z with e|e <;> simp [face,e,ih]

private theorem bridge (L : List (Box (d+1))) (s : Side) (f k : Box d → Nat) :
    total L (fun c => expand s c.1 * overlapSize s c.1 * (if clash s c.1 then k c.2 else f c.2)) ≤
      tri (fun i => price s (total (face i L) f) (total (face i L) k) i) := by
  have e (i : I) : total L (fun c => c.1.hit i * price s (f c.2) (k c.2) i) =
      price s (total (face i L) f) (total (face i L) k) i := by
    rw [faces L (fun t => price s (f t) (k t) i) i]
    cases s with
    | one j | omitOne j =>
      by_cases h : i=j <;> simp [price,h,total_scale,total_const]
  have z := total_le L _ _ (fun c _ => single s c.1 (f c.2) (k c.2))
  simp only [tri,total_plus,e] at z ⊢
  exact z

private theorem funds (s : Side) (f g : I → Nat) {a b : Nat}
    (h : ∀ i, f i ≤ a) (p : ∀ i, g i ≤ b) :
    tri (fun i => price s (f i) (g i) i) ≤
      2*(a + match s with | .one _ => b | .omitOne _ => 0) := by
  have := h 0; have := h 1; have := h 2
  have := p 0; have := p 1; have := p 2
  cases s with
  | one j | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by revert j;decide) with rfl|rfl|rfl <;>
    simp +decide [tri,price] <;> omega

theorem distribution (h : cap L P) (b : Box d) (g : Mask d → Nat) :
    total L (fun c => multiplier b c * jointSize b c * g (profile b c)) ≤ P*2^d*menu b g := by
  induction d generalizing P with
  | zero =>
    have e := h ()
    have j (c : Box 0) : jointSize b c = 1 := rfl
    change total L (fun _ => 1) ≤ P at e
    rw [total_const,Nat.one_mul] at e
    simp only [j,multiplier,profile,Nat.one_mul,total_const,Nat.pow_zero,Nat.mul_one,menu]
    rw [Nat.mul_comm (g ()) L.length]
    exact Nat.mul_le_mul_right _ e
  | succ d ih =>
    let f (c : Box d) := multiplier b.2 c * jointSize b.2 c * g (false,profile b.2 c)
    let k (c : Box d) := multiplier b.2 c * jointSize b.2 c * g (true,profile b.2 c)
    have e (c : Box (d+1)) : multiplier b c * jointSize b c * g (profile b c) =
        expand b.1 c.1 * overlapSize b.1 c.1 * (if clash b.1 c.1 then k c.2 else f c.2) := by
      rw [together,profile,multiplier]
      cases clash b.1 c.1 <;> simp only [Bool.false_eq_true,ite_false,ite_true,f,k] <;> ac_rfl
    rw [funext e]
    refine Nat.le_trans (bridge L b.1 f k) ?_
    have u := funds b.1 (fun i => total (face i L) f) (fun i => total (face i L) k)
      (fun i => ih (child h i) b.2 (fun w => g (false,w)))
      (fun i => ih (child h i) b.2 (fun w => g (true,w)))
    apply Nat.le_trans u
    rw [menu,Nat.pow_succ]
    cases b.1 <;> simp only <;> grind

end Ternary.IrisDist
