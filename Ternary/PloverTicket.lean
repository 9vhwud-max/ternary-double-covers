import Ternary.PloverInflate

/-! Only the selected direction at an empty parent can incur a panel exception. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Pine

/-- Ask for payment on exactly one direction, even if many would work. -/
noncomputable def ask (L : List (Box d)) (p : Window d) (i : Fin d) : Nat := by
  classical
  exact if units L p=[] ∧ axis p i=none ∧ (edges L p i).length%2=1 then
    Shrike.ticket L p i else 0

theorem capacity (L : List (Box d)) (p : Window d) : sumI (ask L p) ≤ 1 := by
  apply Nat.le_trans _ (Shrike.ticket_mass L p)
  apply sumI_mono
  intro i
  unfold ask
  split <;> omega

theorem assigned (h : Double L) (p : Window d) :
    2 ≤ countAt L p+2*sumI (ask L p) := by
  by_cases hz : units L p=[]
  · obtain ⟨i,hi,ho,ht⟩ := Shrike.assigned h p hz
    have he := sumI_ge (ask L p) i
    have hh : ask L p i=1 := by simp [ask,hz,hi,ho,ht]
    omega
  · have hv := even_units h p
    have := List.length_pos_iff.mpr hz
    unfold countAt; omega

noncomputable def inc (L : List (Box d)) (I : List (Fin d)) (i : Fin d) (v : Window d) := by
  classical
  exact if Clean L I v i then 2*live L v i else 0

noncomputable def unpaid (L : List (Box d)) (I : List (Fin d)) (p : Window d) (i : Fin d) :=
  ask L p i * busy L (I.erase i) p

theorem inc_total (L : List (Box d)) (I : List (Fin d)) (v : Window d) :
    total I (fun i => inc L I i v) = meter L I v := by
  classical
  unfold inc meter core
  generalize Clean L I v = p
  induction I with
  | nil => simp
  | cons i l ih =>
    by_cases h : p i <;> simp [h,total_cons,Nat.mul_add,ih]

theorem request (_h : Double L) {i : Fin d} (hi : i∈I) (p : Window d) :
    6 * ask L p i ≤
      (if axis p i=none then sum3 (fun z => inc L I i (child p i z)) else 0) +
      6 * unpaid L I p i := by
  by_cases hz : ask L p i = 0
  · simp [hz]
  have hq : units L p=[] ∧ axis p i=none ∧ (edges L p i).length%2=1 := by
    unfold ask at hz
    split at hz
    · assumption
    · contradiction
  obtain ⟨he,hs,ho⟩ := hq
  by_cases hp : Clean L I p i
  · have hx (z : Fin 3) : inc L I i (child p i z)=2 := by
      have hw : shares I p (child p i z) := (same I p).update hi _
      have hm : Clean L I (child p i z) i := fun w g => hp w (hw.trans g)
      simp [inc,hm,live_child L p i hs,he,ho]
    have hb := Nat.le_trans (sumI_ge (ask L p) i) (capacity L p)
    rw [ite_eq_left hs,sum3,hx,hx,hx]
    omega
  · rw [unpaid,bad_child hs hp,Nat.mul_one]
    omega

theorem collect (h : Double L) {i : Fin d} (hi : i∈I) (P Q : Nat) :
    6*Q*census P Q (fun p => ask L p i) ≤
      P*census P Q (inc L I i) + 6*Q*census P Q (fun p => unpaid L I p i) := by
  have he := census_mono P Q (request h hi)
  rw [census_mul,census_add,census_mul] at he
  have ht := Nat.mul_le_mul_left Q he
  rw [Nat.mul_add Q,transport] at ht
  have hr := Nat.mul_le_mul_left P (census_mono P Q
    (show ∀ v, (if axis v i=none then 0 else inc L I i v) ≤ inc L I i v from
      fun v => by split <;> omega))
  grind

end Ternary.Plover
