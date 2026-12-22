import Ternary.KiteFarPack

/-! A three-quarter bound for any chosen profile, averaged over the
two choices at its first differing singleton. -/
namespace Ternary.KiteFar
open Lower Chart SupportCode Beacon IrisDist
open scoped Classical
set_option maxHeartbeats 2600000
variable {d : Nat} {b : Box d} {L : List (Box d)}

private theorem select {α : Type} (L : List α) (p : α → Prop) [DecidablePred p]
    (f : α → Nat) :
    total (L.filter (fun a => decide (p a))) f =
      total L (fun a => if p a then f a else 0) := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : p a <;> simp [h,ih]

private theorem filtered (p : Safe L) (f : Box d → Bool) : Safe (L.filter f) :=
  mono p (p.nodup.sublist List.filter_sublist) (fun _ u => (List.mem_filter.mp u).1)

theorem cost (h : cap L 1) (b : Box d) (g : Mask d → Nat) :
    total L (fun c => jointSize b c * g (profile b c)) ≤ 2^d*menu b g := by
  have a := distribution h b g
  rw [Nat.one_mul] at a
  apply Nat.le_trans _ a
  apply total_le;intro c _
  exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (positive b c))

theorem double (p : Safe L) (e : ∀ c ∈ L, Aligned b c) (n : b ∉ L)
    (g : Mask d → Nat) :
    2*total L (fun c => jointSize b c*g (profile b c)) ≤ 2^d*menu b g := by
  let f (c) := jointSize b c*g (profile b c)
  have a := cost (spinCap p e n) b g
  have w (c) : f (spin b c) = f c := by
    unfold f;rw [(spinLaw b c).2.1,(spinLaw b c).2.2]
  change total (L ++ L.map (spin b)) f ≤ _ at a
  rw [Nat.two_mul]
  change total L f + total L f ≤ _
  simpa only [total,List.map_append,List.sum_append,List.map_map,Function.comp_def,w] using a

theorem commonSupport (p : Safe L) (e : ∀ c ∈ L, support b = support c) (n : b ∉ L)
    (g : Mask d → Nat) :
    4*total L (fun c => jointSize b c*g (profile b c)) ≤ 3*(2^d*menu b g) := by
  let f (c) := jointSize b c*g (profile b c)
  let V := L.filter (fun c => decide (canon b c = c))
  have z (c) (q : c ∈ V) : Aligned b c :=
    ⟨e _ (List.mem_filter.mp q).1,of_decide_eq_true (List.mem_filter.mp q).2⟩
  have o : 2*total V f ≤ 2^d*menu b g :=
    double (filtered p _) z (fun q => n (List.mem_filter.mp q).1) g
  have i : total L (fun c => f (canon b c)) ≤ 2^d*menu b g := by
    have := cost (canonCap p e) b g
    change total (L.map (canon b)) f ≤ _ at this
    simpa only [total,List.map_map,Function.comp_def] using this
  have k (c) (q : c ∈ L) : 2*f c ≤ f (canon b c) + if canon b c=c then f c else 0 := by
    by_cases y : canon b c = c
    · rw [y,ite_eq_left rfl];omega
    have a := normalize (e _ q)
    rw [ite_eq_right y,Nat.add_zero]
    unfold f
    rw [a.2.1,←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (a.2.2.2 y)
  have t := total_le L _ _ k
  rw [total_scale,total_plus,←select L (fun c => canon b c = c) f] at t
  change 2 * total L f ≤ _ + total V f at t
  change 4 * total L f ≤ _
  omega

noncomputable def same (g : Mask d → Nat) (b c : Box d) :=
  if b≠c ∧ support b=support c then jointSize b c*g (profile b c) else 0

theorem sameRow (p : Safe L) (b : Box d) (g : Mask d → Nat) :
    4*total L (same g b) ≤ 3*(2^d*menu b g) := by
  let P (c) := b≠c ∧ support b=support c
  unfold same
  rw [←select L P (fun c => jointSize b c * g (profile b c))]
  apply commonSupport (filtered p _)
  · intro c u
    have y : P c := of_decide_eq_true (List.mem_filter.mp u).2
    exact y.2
  intro u
  have y : P b := of_decide_eq_true (List.mem_filter.mp u).2
  exact y.1 rfl

end Ternary.KiteFar
