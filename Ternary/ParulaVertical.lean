import Ternary.OystercatcherResidual

namespace Ternary.Parula
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)} {v c : Window d} {I J : List (Fin d)}
open Plover Loon
open Zosterops (orderRate rankRate fixedRate tune)
variable {U Z : Weight d} {P Q A B F : Nat} {V : Register d}

/-! Only a star parent is needed to witness an erased panel. -/

section
/-- An upper shadow of the erased set may include extra points.
A single step only replaces a symbol by a star. -/
structure Shadow (U Z : Weight d) : Prop where
  keep : ∀ v, U v ≤ Z v
  up : ∀ v, 0<U v → ∀ i, 0<Z (put v i none)

theorem pays_shadow (g : Pays L V U) (s : Shadow U Z) : Pays L V Z := by
  constructor
  · exact fun v h => g.full v (by have := s.keep v; omega)
  · exact fun I v h => g.axis I v (by have := s.keep v; omega)

theorem grow (Z : Weight d) (v : Window d) (hj : I ⊆ J) :
    near Z I v ≤ near Z J v := by
  unfold near
  split
  · next h =>
    obtain ⟨w,hw,hz⟩ := h
    rw [ite_eq_left (show ∃ w, shares J v w ∧ 0<Z w from ⟨w,hw.restrict hj,hz⟩)]
    exact Nat.le_refl _
  · exact Nat.zero_le _

theorem escape {i : Fin d} (s : Shadow U Z) (V : Register d) (hv : axis v i=none)
    (he : 0<near U I v) :
    near (posted V Z) (I.erase i) v = 1 := by
  unfold near at he
  split at he
  · next h =>
    obtain ⟨w,hw,hu⟩ := h
    have ht : shares (I.erase i) v (put w i none) := by
      intro j hj
      by_cases hj' : j=i
      · subst j; rw [axis_put_self,hv]
      rw [axis_put_other _ i j _ (Ne.symm hj')]
      exact hw j (fun h => hj ((List.mem_erase_of_ne hj').mpr h))
    exact noticed ht (show 0<posted V Z (put w i none) by
      have := s.up w hu i
      unfold posted; omega)
  · omega

theorem charged (g : Pays L V U) (s : Shadow U Z) (J : List (Fin d)) (v : Window d) :
    busy L J v ≤ near (posted V Z) J v := by
  unfold busy
  split
  · next h =>
    obtain ⟨w,hw,hn⟩ := h
    have hp : 0<countAt L w := List.length_pos_iff.mpr hn
    have he : 0<posted V Z w := by
      unfold posted
      by_cases hz : Z w=0
      · have := (pays_shadow g s).full w hz
        omega
      omega
    exact Nat.le_of_eq (noticed hw he).symm
  · exact Nat.zero_le _

theorem shared (U : Weight d) {v w : Window d} (h : shares I v w) :
    near U I v = near U I w := by
  have he : (∃ u, shares I v u ∧ 0<U u) ↔ ∃ u, shares I w u ∧ 0<U u :=
    ⟨fun ⟨u,hu,hp⟩ => ⟨u,h.symm.trans hu,hp⟩,fun ⟨u,hu,hp⟩ => ⟨u,h.trans hu,hp⟩⟩
  unfold near
  split <;> split
  · rfl
  · next h₁ h₂ => exact False.elim (h₂ (he.mp h₁))
  · next h₁ h₂ => exact False.elim (h₁ (he.mpr h₂))
  · rfl
end

/-! Combine erasures and lack of cleanliness before suppressing an axis. -/

section
noncomputable def accept (U : Weight d) (I : List (Fin d)) (f : Weight d)
    (v : Window d) := if near U I v=0 then f v else 0

noncomputable def feeAt (L : List (Box d)) (D : Weight d) (I : List (Fin d))
    (v : Window d) (i : Fin d) := ask L v i * near D (I.erase i) v
noncomputable def losses (L : List (Box d)) (D : Weight d) (I : List (Fin d)) (v : Window d) :=
  total I (feeAt L D I v)

theorem request (h : Double L) (g : Pays L V U) (s : Shadow U Z)
    {i : Fin d} (hi : i∈I) (v : Window d) :
    6 * ask L v i ≤
      (if axis v i=none then sum3 (fun z => accept U I (inc L I i) (child v i z)) else 0) +
      6 * feeAt L (posted V Z) I v i := by
  by_cases he : near U I v=0
  · have hu (z : Fin 3) : accept U I (inc L I i) (child v i z) = inc L I i (child v i z) := by
      have hh : shares I v (child v i z) := (same I v).update hi _
      exact ite_eq_left ((shared U hh).symm.trans he)
    simp only [hu]
    apply Nat.le_trans (Plover.request h hi v)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (charged g s _ _))) _
  by_cases hv : axis v i=none
  · rw [feeAt,escape s V hv (Nat.pos_of_ne_zero he),Nat.mul_one]
    exact Nat.le_add_left _ _
  have hz : ask L v i=0 := by simp [ask,hv]
  simp [hz]

theorem collect (h : Double L) (g : Pays L V U) (s : Shadow U Z)
    {i : Fin d} (hi : i∈I) (P Q : Nat) :
    6*Q*census P Q (fun v => ask L v i) ≤
      P*census P Q (accept U I (inc L I i)) +
        6*Q*census P Q (fun v => feeAt L (posted V Z) I v i) := by
  have he := census_mono P Q (request h g s hi)
  rw [census_mul,census_add,census_mul] at he
  have ht := Nat.mul_le_mul_left Q he
  rw [Nat.mul_add Q,transport] at ht
  have hr := Nat.mul_le_mul_left P (census_mono P Q
    (show ∀ v, (if axis v i=none then 0 else accept U I (inc L I i) v) ≤
        accept U I (inc L I i) v from fun v => by split <;> omega))
  grind

theorem accept_total (U : Weight d) (L : List (Box d)) (I : List (Fin d)) (v : Window d) :
    total I (fun i => accept U I (inc L I i) v) = accept U I (meter L I) v := by
  by_cases he : near U I v=0
  · simpa only [accept,he,ite_true] using inc_total L I v
  simp [accept,he,total_const]

theorem invoice (h : Double L) (g : Pays L V U) (s : Shadow U Z) (P Q : Nat) (I : List (Fin d)) :
    6*Q*census P Q (orders L I) ≤
    P*census P Q (accept U I (meter L I)) + 6*Q*census P Q (losses L (posted V Z) I) := by
  have ht := total_le I _ _ (fun _ hi => collect h g s hi P Q)
  rw [total_plus,total_scale,total_scale,total_scale] at ht
  unfold orders losses
  rw [←funext (accept_total U L I),census_list,census_list,census_list]
  exact ht
end

end Ternary.Parula
