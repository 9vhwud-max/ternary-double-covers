import Ternary.DawnCutArrival

/-! Cut only the residual graph; the price of departures arriving in
pairs is removed even when neither incident edge has been selected. -/
namespace Ternary.DawnCut
open Active Active.Refine Lower Chart SupportCode Beacon CometInd CometCore
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 1700000
variable {d : Nat} {L : List (Box d)} {x : Window d}

variable {p : Box d → Nat}

def crack (p : Box d → Nat) (b c : Box d) := if p b = p c then 1 else 0

def marked (L : List (Box d)) (x : Window d) (p : Box d → Nat) :=
  total L fun b => p b * residue L x b

private theorem flip (L : List (Box d)) (x : Window d) (e : ∀ b, p b ≤ 1) :
    marked L x p % 2 =
      (duos L (silent x) + discounted (crack p) L x) % 2 := by
  have u := totalMod L (fun b => p b * total L (silent x b))
  have h (b) : p b * total L (silent x b) % 2 = p b * residue L x b := by
    rcases (show p b = 0 ∨ p b = 1 by have := e b;omega) with t|t <;> simp [residue,t]
  rw [funext h,hand] at u
  have w (b c) : (p b+p c)*silent x b c + crack p b c * silent x b c =
      silent x b c + 2*((p b*p c)*silent x b c) := by
    rcases (show p b = 0 ∨ p b = 1 by have := e b;omega) with a|a <;>
      rcases (show p c = 0 ∨ p c = 1 by have := e c;omega) with t|t <;>
      simp [crack,a,t] <;> omega
  have a (A : List (Box d)) :
      duos A (fun b c => (p b+p c)*silent x b c) + discounted (crack p) A x =
      duos A (silent x) + 2*duos A (fun b c => (p b*p c)*silent x b c) := by
    unfold discounted
    induction A with
    | nil => rfl
    | cons b A ih =>
      have s := congrArg (total A) (funext (w b))
      rw [total_plus,total_plus,total_scale] at s
      simp only [duos];omega
  have := a L
  unfold marked
  omega

theorem oneCut (h : Double L) (e : ∀ b, p b ≤ 1) (x : Window d) :
    1 ≤ duos L (bright x) + marked L x p + discounted (crack p) L x := by
  have a := flip L x e
  have b := remainder h x
  omega

theorem localCut (h : Double L) (e : ∀ b, p b ≤ 1) (x : Window d) :
    2 + 2*refund L x ≤ count L x + 2*discounted (crack p) L x := by
  let q := fun b => 1-p b
  have a := oneCut h e x
  have b := oneCut (p:=q) h (by intro c; unfold q;omega) x
  have v : marked L x p + marked L x q = boundary L x := by
    have s (b) : p b * residue L x b + q b * residue L x b = residue L x b := by
      rcases (show p b = 0 ∨ p b = 1 by have := e b;omega) with u|u <;> simp [q,u]
    rw [marked,marked,←total_plus,funext s];rfl
  have t : crack q = crack p := by
    funext b c
    have r : q b = q c ↔ p b = p c := by
      have := e b;have := e c;unfold q;omega
    simp only [crack,r]
  rw [t] at b
  have y := localMarks h x
  omega

theorem cut (h : Double L) (e : ∀ b, p b ≤ 1) :
    2*4^d + 2*pairsSaved L ≤ 2^d*L.length + 2*rate (crack p) L := by
  have a := census_mono 1 1 (localCut h e)
  rw [census_add,census_const,census_mul,census_add,census_count,census_mul,discountedTotal] at a
  exact a

private theorem lower (L : List (Box d)) (e : 2*4^d ≤ 2*(2^d*L.length)) :
    2^d ≤ L.length := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem cutCriterion (h : Double L) (e : ∀ b, p b ≤ 1)
    (cheap : 2*rate (crack p) L ≤ 2^d*L.length + 2*pairsSaved L) : 2^d ≤ L.length := by
  apply lower
  have := cut h e
  omega

end Ternary.DawnCut
