import Ternary.JointNine
import Ternary.Verified

/-!
# A price on one marked axis in dimension nine
The three sections at a chosen coordinate are evaluated separately
from the full cover. A large box only earns a surcharge when that
axis is one of its pair sides.
-/
namespace Ternary.Joint
open Lower Chart

private def up (d : Nat) (g : Nat → Nat) (k : Nat) :=
  (d-k)*g k + 2*k*g (k-1)

private def fifth := up 8 (up 7 (up 6 (fun _ => 1)))
private def unitLayer (t s : Nat) := if s=t then 1 else 0

private def slice8 (k : Nat) :=
  4130 * Step.budget 8 (unitLayer 2) k + 15680000 * fifth k

private theorem slice_test (L : List (Box 8)) (h : Double L) :
    4130*1028764800 + 15680000*371952 ≤ total L (fun b => slice8 (pairs b)) := by
  have h5 (A : List (Box 5)) (ha : Double A) : 41 ≤ total A (fun _ => 1) := by
    rw [total_const,Nat.one_mul]; exact five_exact.2 A ha
  have h6 := lift_cost (d:=5) (fun _ => 1) 41 h5
  have h7 := lift_cost (d:=6) (up 6 (fun _ => 1)) _ h6
  have h8 : 371952 ≤ total L (fun b => fifth (pairs b)) :=
    lift_cost (d:=7) (up 7 (up 6 (fun _ => 1))) _ h7 L h
  have ht : 1028764800 ≤ total L (fun b => Step.budget 8 (unitLayer 2) (pairs b)) :=
    Step.layer (unitLayer 2) h
  unfold slice8
  rw [total_plus,total_scale,total_scale]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ht) (Nat.mul_le_mul_left _ h8)

private def surcharge (k p : Nat) := if 6 ≤ k then p else 0

/-- Number of occurrences with at least six pairs including axis i. -/
def heavy (L : List (Box 9)) (i : Fin 9) :=
  total L (fun b => surcharge (pairs b) (isPair (axis b i)))

set_option maxHeartbeats 2000000 in
private theorem tariff : ∀ t : Fin 9, ∀ p : Fin 2,
    23027 * Step.budget 9 (unitLayer 6) (t.val+p.val) +
    (1+p.val) * slice8 t.val + 111720000 * 2^(t.val+p.val) ≤
    70748160000 + 70748160000 * surcharge (t.val+p.val) p.val := by decide +kernel

theorem marked_axis {L : List (Box 9)} (h : Double L) (i : Fin 9) :
    527 ≤ L.length + heavy L i := by
  have hs (v : Fin 3) := slice_test _ (restrict_double h i v)
  have ht := Nat.add_le_add (Nat.add_le_add (hs 0) (hs 1)) (hs 2)
  simp only [restrict_total, ← total_plus, ← Nat.add_mul, side_mass] at ht
  have hp : 114307200 ≤ total L (fun b => Step.budget 9 (unitLayer 6) (pairs b)) :=
    Step.layer (unitLayer 6) h
  have he := total_le L (fun b => 23027 * Step.budget 9 (unitLayer 6) (pairs b) +
    (1+isPair (axis b i)) * slice8 (pairs (shrink b i)) + 111720000 * 2^pairs b)
    (fun b => 70748160000 + 70748160000 * surcharge (pairs b) (isPair (axis b i)))
    (fun b _ => by
      rw [pairs_shrink b i]
      exact tariff ⟨_,Nat.lt_succ_of_le (pairs_le (shrink b i))⟩
        ⟨_,by cases axis b i <;> simp⟩)
  rw [total_plus,total_plus,total_scale,total_scale,volume h,total_plus,total_const,total_scale] at he
  have hi : 30243017952000 ≤ total L (fun b =>
     (1+isPair (axis b i)) * slice8 (pairs (shrink b i))) := ht
  unfold heavy
  omega

theorem heavy_required {L : List (Box 9)} (h : Double L) (hm : L.length < 512)
    (i : Fin 9) : 16 ≤ heavy L i := by
  have := marked_axis h i; omega

theorem sparse_threshold {L : List (Box 9)} (h : Double L)
    (hs : ∃ i, heavy L i ≤ 15) : 512 ≤ L.length := by
  obtain ⟨i,he⟩ := hs
  have := marked_axis h i; omega

end Ternary.Joint
