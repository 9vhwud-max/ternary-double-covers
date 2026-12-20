import Ternary.PairPlane
import Ternary.PairSelect

/-! The two controlling coordinates need not be the same in distinct
fibres. The residual estimate keeps both exterior bonus and tax. -/
namespace Ternary.Active.Refine.Cascade.Pair
open Chart Lower
open scoped Classical
variable {d : Nat} {L : List (Box d)} {A : Fin d → Prop}

noncomputable def doublePart (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  if Control L A x then mixed L A x else 0

noncomputable def rest (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :=
  if Control L A x then 0 else mixed L A x

theorem mixed_price (cov : Double L) (five : size A = 5)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    Invoice L 33 32 (doublePart L A) := by
  have eq : doublePart L A = fun x => sumI (fun i => sumI (fun j => H L A i j x * Y L A x)) :=
    funext fun x => (sum_H L A x).symm
  rw [eq]
  apply invoice_sum
  intro i
  apply invoice_sum
  intro j
  by_cases e : ∃ x, H L A i j x ≠ 0
  · obtain ⟨x,p⟩ := e
    obtain ⟨ai,aj,ne⟩ := axes_of_H p
    exact frame_price cov five (shield_sink sink _) ai aj ne (frame_H L A i j)
  have z (x) : H L A i j x = 0 := Classical.byContradiction fun p => e ⟨x,p⟩
  simp [Invoice,subtotal,z,census_const]

theorem parts (L : List (Box d)) (A : Fin d → Prop) (x : Window d) :
    Key L A x + doublePart L A x + rest L A x = Y L A x := by
  have := key_sub L A x
  unfold doublePart rest mixed remaining
  split <;> omega

theorem balance (cov : Double L) (five : size A = 5)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 5)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    5280*4^d + 1155*census 1 1 (Key L A) + 165*census 1 1 (doublePart L A) +
      88*census 1 1 (Outer.bonus L A) ≤
    5280*(2^d * L.length) + 480*census 1 1 (rest L A) + 88*census 1 1 (Outer.tax L A) := by
  have v (x) : active L A x + (Key L A x + doublePart L A x + rest L A x) = 1 := by
    rw [parts,outside_odd]
  have n := congrArg (census 1 1) (funext v)
  rw [census_add,census_add,census_add,census_const,Nat.one_mul] at n
  change _ = 4^d at n
  have m : subtotal (active L A) (count L) + (subtotal (Key L A) (count L) +
      subtotal (doublePart L A) (count L) + subtotal (rest L A) (count L)) = 2^d * L.length := by
    unfold subtotal; rw [←census_add,←census_add,←census_add]
    simp only [←Nat.add_mul,v,Nat.one_mul,census_count]
  have e : 60 * census 1 1 (active L A) + census 1 1 (Outer.bonus L A) =
      60 * subtotal (active L A) (count L) + census 1 1 (Outer.tax L A) := by
    simpa only [subtotal,Nat.one_mul] using Outer.balance cov hw (fun _ => 1) (fun _ _ _ _ => rfl)
  have eligible (x) (p : rest L A x ≠ 0) (z : count L x = 0) :
      ∃ i, ¬ A i ∧ field L i x % 2 = 1 := by
    have := parts L A x
    have := outside_odd (L:=L) (A:=A) x
    obtain ⟨i,_,g⟩ := starred cov z
    have off : Y L A x = 1 := by omega
    exact ⟨i,fun a => Y_eq.mp off ⟨i,a,g⟩,g⟩
  have b := Outer.local_five cov (inside_bound five) (rest L A) eligible (uncontrolled_stable sink)
  have c := whole_cost cov (fun _ => Modular.five) five (key_sub L A) (key_fixed L A)
  have r := mixed_price cov five sink
  unfold Invoice at r
  omega

theorem residual (cov : Double L) (five : size A = 5)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j) :
    352*4^d + 11*census 1 1 (Y L A) + 66*census 1 1 (Key L A) ≤
      352*(2^d * L.length) + 43*census 1 1 (rest L A) := by
  have t := balance cov five (fun i a => Nat.le_trans (hw i a) (by decide)) sink
  rw [funext (Outer.tax_free cov hw),census_const,Nat.zero_mul] at t
  have m := congrArg (census 1 1) (funext (parts L A))
  rw [census_add,census_add] at m
  omega

theorem two_control (cov : Double L) (five : size A = 5)
    (hw : ∀ i, A i → sumI (band L A i) ≤ 4)
    (sink : ∀ i j, ¬A i → A j → ¬changes L i j)
    (c : ∀ x, mixed L A x ≠ 0 → Control L A x) :
    32*4^d + census 1 1 (Y L A) + 6*census 1 1 (Key L A) ≤ 32*(2^d * L.length) := by
  have t := residual cov five hw sink
  have a (x) : rest L A x = 0 := by
    unfold rest; split
    · rfl
    next e => exact Classical.byContradiction fun p => e (c x p)
  rw [funext a,census_const,Nat.zero_mul] at t
  omega

end Ternary.Active.Refine.Cascade.Pair
