import Ternary.VireoTicket

namespace Ternary.Vireo
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover
variable {d a z t : Nat} {L R : List (Box d)} {b e : Box d}
  {I J : List (Fin d)} {c v : Window d} {f h g : Weight d}

/-! Partition a score and its support among the anchors. -/

section
theorem single_box (P Q : Nat) (I : List (Fin d)) (c : Window d) (b : Box d)
    (f : Weight d) : onBox P Q I c b f = panel P Q I c (fun v => mark b v*f v) := by
  have ht := onBox_total P Q I c [b] (fun _ => f)
  simp only [total_cons,total_nil,Nat.add_zero] at ht
  rw [ht]
  apply congrArg (panel P Q I c)
  funext v
  by_cases hv : vol v b=1 <;> simp [mark,units,hv,total_cons]

theorem full_bill (P Q : Nat) (ha : 1≤a) (hu : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) (hb : b∈L) (hz : 0<z)
    (paid : ∀ w, 0<f w → Offered L a z J b w (f w)) :
    (2*fogMass a^J.length) * panel P Q I c f ≤
      (z*fogMass a^J.length)*panel P Q I c (mark b) +
        z * panel P Q I c (fun v => fired f v * fog a J (countAt L) v) := by
  have he : (fun v => mark b v * f v)=f := by
    funext v
    by_cases hv : 0<f v
    · simp [mark,(paid v hv).1]
    simp [show f v=0 by omega]
  have hg (v) : mark b v * (fired f v * fog a J (countAt L) v) =
      fired f v * fog a J (countAt L) v := by
    by_cases hv : 0<f v
    · simp [mark,(paid v hv).1]
    simp [fired,show f v=0 by omega]
  have ht := ticket P Q ha hu hj hn hb hz paid
  rw [single_box,single_box,single_box,he] at ht
  simpa only [hg,Nat.mul_one] using ht

theorem split_claims (f : Weight d) (L : List (Box d)) (a z : Nat)
    (J : List (Fin d)) (b : Box d) :
    ∃ g h : Weight d,
      (∀ v, 0<g v → Offered L a z J b v (g v)) ∧
      (∀ v, 0<h v → h v=f v ∧ ¬Offered L a z J b v (f v)) ∧
      f=(fun v => g v+h v) ∧ fired f=(fun v => fired g v+fired h v) := by
  classical
  let B := fun v => Offered L a z J b v (f v)
  let g := fun v => if B v then f v else 0
  let h := fun v => if B v then 0 else f v
  refine ⟨g,h,?_,?_,?_,?_⟩
  · intro v
    by_cases hv : B v
    · rw [show g v=f v by simp [g,hv]]; exact fun _ => hv
    simp [g,hv]
  · intro v
    by_cases hv : B v
    · simp [h,hv]
    rw [show h v=f v by simp [h,hv]]
    exact fun _ => ⟨rfl,hv⟩
  · funext v
    by_cases hv : B v <;> simp [g,h,hv]
  · funext v
    by_cases hv : B v <;> simp [fired,g,h,hv]
end

/-! Charge the support once, even for an unbounded number of marks. -/

section
/-- The batch L is a fixed reference throughout the induction.
The score and its support both partition across the split. -/
theorem assign (P Q : Nat) (ha : 1≤a) (hu : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) (hz : 0<z)
    (hr : R ⊆ L) (hh : ∀ v, 0<f v → ∃ b∈R, Offered L a z J b v (f v)) :
    (2*fogMass a^J.length) * panel P Q I c f ≤
      (z*fogMass a^J.length)*panel P Q I c (countAt R) +
        z * panel P Q I c (fun v => fired f v * fog a J (countAt L) v) := by
  induction R generalizing f with
  | nil =>
    have he : f=fun _ => 0 := by
      funext v
      exact Nat.eq_zero_of_not_pos (fun ht => by simpa using hh v ht)
    simp [he,panel,census_const]
  | cons b R ih =>
    obtain ⟨g,k,hg,hk,hf,ht⟩ := split_claims f L a z J b
    have h1 := full_bill P Q ha hu hj hn (hr List.mem_cons_self) hz hg
    have pay (v : Window d) (hv : 0<k v) : ∃ e∈R, Offered L a z J e v (k v) := by
      obtain ⟨he,no⟩ := hk v hv
      rw [he] at hv ⊢
      obtain ⟨e,hmem,ho⟩ := hh v hv
      rcases List.mem_cons.mp hmem with rfl|hm
      · exact (no ho).elim
      exact ⟨e,hm,ho⟩
    have h2 := ih (f:=k) (fun _ h => hr (List.mem_cons_of_mem _ h)) pay
    have he : countAt (b::R)=fun v => mark b v+countAt R v := by
      funext v
      rw [←count_marks,←count_marks,total_cons]
    rw [ht,he,hf]
    simp only [Nat.add_mul,panel_plus,Nat.mul_add]
    omega

theorem maximum_bill (P Q : Nat) (ha : 1≤a) (hu : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) (hz : 0<z)
    (hh : ∀ v, 0<f v → ∃ b∈L, Offered L a z J b v (f v)) :
    panel P Q I c f ≤ z * panel P Q I c (countAt L) := by
  have ht := assign P Q ha hu hj hn hz (R:=L) (fun _ h => h) hh
  have he (v : Window d) (_ : shares I c v) :
      fired f v * fog a J (countAt L) v ≤ fog a J (countAt L) v := by
    unfold fired; split <;> simp
  have hh' := Nat.le_trans (panel_le P Q I c he) (fog_bound ha P Q c hj (countAt L))
  have := Nat.mul_le_mul_left z hh'
  apply Nat.le_of_mul_le_mul_left _ (show 0<fogMass a^J.length from Nat.pow_pos (fog_pos a))
  grind
end

end Ternary.Vireo
