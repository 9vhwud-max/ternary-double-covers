import Ternary.PloverBusy

/-! A uniform estimate on all the marked neighbours inside a panel. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

def headCost (i : Fin d) (f : Weight d) (v : Window d) :=
  if axis v i=none then f v else 0

def tailCost (i : Fin d) (f : Weight d) (v : Window d) :=
  if axis v i=none then 0 else f v

private theorem split_cost (i : Fin d) (P Q : Nat) (f : Weight d) :
    census P Q f = census P Q (headCost i f) + census P Q (tailCost i f) := by
  rw [← census_add]
  apply congrArg
  funext v
  unfold headCost tailCost
  split <;> simp

theorem inflate_bill {P Q : Nat} (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) (i : Fin d) (f : Weight d) :
    census P Q (inflate i f) ≤ 5*census P Q f := by
  have hx : Q*census P Q (headCost i (inflate i f)) =
      Q*census P Q (headCost i f) + P*census P Q (tailCost i f) := by
    unfold tailCost
    rw [←transport P Q i,←Nat.mul_add,←census_add]
    apply congrArg; apply congrArg; funext v
    unfold headCost inflate
    split
    · next h => rw [show put v i none = v from by simpa only [h] using put_back v i]
    · simp
  have hy : P*census P Q (tailCost i (inflate i f)) =
      Q*(3*census P Q (headCost i (inflate i f))) := by
    unfold tailCost
    rw [←transport P Q i,←census_mul P Q 3]
    apply congrArg; apply congrArg; funext v
    simp only [headCost,inflate,sum3,child,put_twice]
    split <;> omega
  have he : Q*census P Q (headCost i (inflate i f)) ≤ P*census P Q f := by
    rw [hx,split_cost i P Q f,Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hq) (Nat.le_refl _)
  have ht := Nat.mul_le_mul_left (P+3*Q) he
  have hu := Nat.mul_le_mul_right (P*census P Q f) (show P+3*Q≤5*Q by omega)
  rw [split_cost i P Q (inflate i f)]
  have hv := congrArg (fun x => Q*x) hy
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Q*P from Nat.mul_pos hz (by omega))
  grind

theorem busy_bound (L : List (Box d)) (I : List (Fin d)) {P Q : Nat}
    (hz : 0<Q) (hq : Q≤P) (hp : P≤2*Q) :
    census P Q (busy L I) ≤ 5^I.length*census P Q (countAt L) := by
  induction I with
  | nil =>
    simp only [List.length_nil,Nat.pow_zero,Nat.one_mul]
    apply census_mono
    intro v
    unfold busy countAt
    split
    · next h =>
      obtain ⟨w,hw,h0⟩ := h
      rw [hw.fixed] at h0
      exact List.length_pos_iff.mpr h0
    · exact Nat.zero_le _
  | cons i l ih =>
    have ht := Nat.le_trans (census_mono P Q (busy_step L i l))
      (inflate_bill hz hq hp i (busy L l))
    have := Nat.mul_le_mul_left 5 ih
    rw [List.length_cons,Nat.pow_succ]
    grind

end Ternary.Plover
