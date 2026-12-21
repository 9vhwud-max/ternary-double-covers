import Ternary.AuroraSwitch

/-! Hidden bins must be sums of actual 2-by-2 rectangles on every
    tail plane, not just arbitrary nonnegative parity lifts. -/
namespace Ternary.BeaconSparse
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot Cascade RG Carrier
open scoped Classical
open AuroraDense
set_option maxHeartbeats 2000000
variable {n : Nat} {j k : Fin n} {L : List (Box (n+1))} {i : Fin (n+1)}

def face (j k : Fin n) (f : Window n → Nat) := allAt j (allAt k f)

private theorem row_le {f g : Window n → Nat} (i : Fin n) (h : ∀ x, f x ≤ g x)
    (y : Window n) : allAt i f y ≤ allAt i g y := by
  unfold allAt sum4 sum3
  exact Nat.add_le_add (h _) (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _))

theorem face_le {f g : Window n → Nat} (j k : Fin n) (h : ∀ x, f x ≤ g x)
    (y : Window n) : face j k f y ≤ face j k g y :=
  row_le j (row_le k h) y

private theorem row_add (i : Fin n) (f g : Window n → Nat) :
    allAt i (fun x => f x + g x) = fun y => allAt i f y + allAt i g y := by
  funext y; simp only [allAt,sum4,sum3]; omega

theorem face_add (j k : Fin n) (f g : Window n → Nat) :
    face j k (fun x => f x + g x) = fun y => face j k f y + face j k g y := by
  unfold face;rw [row_add,row_add]

theorem face_mul (j k : Fin n) (r : Nat) (f : Window n → Nat) :
    face j k (fun x => r*f x) = fun y => r*face j k f y := by
  funext y;simp only [face,allAt,sum4,sum3,Nat.mul_add]

theorem face_census (j k : Fin n) (f : Window n → Nat) :
    census 1 1 (face j k f) = 16*census 1 1 f := by
  unfold face;rw [average,average];omega

/-- Each potential hidden box marks at most three required corners.
    This is a test of the prescribed mask, not of the actual hidden bins. -/
def Torn (j k : Fin n) (q : Window n → Nat) (y : Window n) : Prop :=
  ∀ b : Box n, face j k (fun x => q x * oddHit x b) y ≤ 3

private theorem masked (h : j ≠ k) {q : Window n → Nat} (le : ∀ x, q x ≤ 1)
    {y : Window n} (u : Torn j k q y) (P : List (Box n)) :
    4*face j k (fun x => q x * count P x) y ≤ 3*face j k (count P) y := by
  induction P with
  | nil => simp [face,allAt,sum4,sum3,count]
  | cons b P ih =>
    have f := face_le (g:=fun x => oddHit x b) (f:=fun x => q x * oddHit x b) j k
      (fun x => by simpa using Nat.mul_le_mul_right (oddHit x b) (le x)) y
    have d : face j k (fun x => oddHit x b) y % 4 = 0 := by
      have e : count [b] = fun x => oddHit x b := by funext; simp [count,total_cons]
      simpa only [face,e] using square_dvd [b] y h
    have t := u b
    rw [show count (b::P) = fun x => oddHit x b + count P x by
      funext;exact total_cons _ _ _]
    simp only [Nat.mul_add,face_add]
    by_cases z : face j k (fun x => oddHit x b) y = 0 <;> omega

noncomputable def quota (j k : Fin n) (q : Window n → Nat) (y : Window n) :=
  if Torn j k q y then 4*((face j k q y+2)/3) else 4*((face j k q y+3)/4)

theorem lift (h : j ≠ k) {q : Window n → Nat} {P : List (Box n)}
    (u : ∀ x, count P x % 2 = q x) (y : Window n) :
    face j k q y ≤ quota j k q y ∧ quota j k q y ≤ face j k (count P) y := by
  have m : face j k (count P) y % 4 = 0 := square_dvd _ _ h
  have a : face j k q y ≤ face j k (count P) y :=
    face_le _ _ (fun x => by rw [←u];omega) _
  unfold quota;split
  · rename_i t
    have b : face j k q y ≤ face j k (fun x => q x * count P x) y := by
      apply face_le;intro x
      by_cases e : count P x = 0
      · simp [←u,e]
      exact Nat.le_mul_of_pos_right _ (by omega)
    have := masked h (fun x => by rw [←u];omega) t P
    omega
  omega

noncomputable def extra (L : List (Box (n+1))) (i : Fin (n+1)) (j k : Fin n)
    (y : Window n) :=
  sum3 fun a => quota j k (prescribed L i a) y - face j k (prescribed L i a) y

theorem spill (h : Double L) (p : j ≠ k) (i : Fin (n+1)) (y : Window n) :
    face j k (AuroraDense.score L i) y + extra L i j k y ≤ face j k (hidden L i) y := by
  have b (a) := lift p (invisible h i a) y
  have := b 0;have := b 1;have := b 2
  unfold AuroraDense.score hidden
  simp only [extra,sum3,face_add];omega

theorem mass (h : Double L) (p : j ≠ k) (i : Fin (n+1)) :
    16*(2^n*singles L i + census 1 1 (raw L i) + 2*census 1 1 (loss L i)) +
      census 1 1 (extra L i j k) ≤ 16*(2^n*L.length) := by
  have a := census_mono 1 1 (spill h p i)
  rw [census_add,face_census,face_census,funext (exact_score h i),census_add,census_mul] at a
  unfold hidden at a
  simp only [sum3,census_add,census_count] at a
  rw [←bin_sum L i];simp only [sum3,Nat.mul_add];omega

end Ternary.BeaconSparse
