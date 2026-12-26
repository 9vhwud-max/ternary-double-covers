import Ternary.PloverLink

/-! Compare noise from the entire list with the square of the distance excess. -/
namespace Ternary.Plover
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

theorem total_at {α : Type} (f : α → Nat) {L : List α} {x : α} (hx : x∈L) :
    f x ≤ total L f := by
  induction L with
  | nil => contradiction
  | cons y l ih =>
    rw [total_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    · have := ih h; omega

theorem recorded (hb : b∈L) {v : Window d} (hv : vol v b=1) : b∈units L v :=
  List.mem_filter.mpr ⟨hb,decide_eq_true hv⟩

theorem partner {v : Window d} (h : countAt L v=2) (hb : b∈units L v) (J : List (Fin d)) :
    ∃ e∈units L v, spread L J v = distance J b e := by
  have he : ∃ p q, units L v = [p,q] := by
    unfold countAt at h
    cases hr : units L v with
    | nil => rw [hr] at h; simp at h
    | cons p ps =>
      cases ps with
      | nil => rw [hr] at h; simp at h
      | cons q qs =>
        cases qs with
        | nil => exact ⟨p,q,rfl⟩
        | cons z zs => rw [hr] at h; simp at h
  obtain ⟨p,q,he⟩ := he
  simp only [he,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl
  · refine ⟨q,by simp [he],?_⟩
    unfold spread; rw [he]; rfl
  · refine ⟨p,by simp [he],?_⟩
    have hd (x y : Side) : diff x y = diff y x := by
      cases x <;> cases y <;> simp [diff,eq_comm]
    unfold spread distance
    apply congrArg (total J)
    funext i
    rw [he,prodAt,hd]

theorem light_payment (a : Nat) (J : List (Fin d)) {v : Window d} (hb : b∈units L v) :
    fogMass a^J.length * (profit a L J v)^2 ≤
      scale a ^ 2 * total L (fun e => gain a b e J*mark e v) := by
  by_cases h : countAt L v=2
  · obtain ⟨e,he,hs⟩ := partner h hb J
    obtain ⟨s,hr,hg⟩ := gain_value a b e J
    have hp := total_at (fun e => gain a b e J*mark e v) (List.mem_filter.mp he).1
    have hv := of_decide_eq_true (List.mem_filter.mp he).2
    simp only [mark,hv,ite_true,Nat.mul_one] at hp
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ hp)
    simp only [profit,lit,h,ite_true,Nat.one_mul,hs,hr,hg]
    exact tangent a s _
  · simp [profit,lit,h]

theorem reflect_mark {a : Nat} (ha : 1 ≤ a) (h : Uniform L I c J)
    (hj : J⊆I) (hn : J.Nodup) {v : Window d} (hv : shares I c v)
    (hb : b∈units L v) (he : e∈L) :
    gain a b e J * echo a b J (mark e) v ≤
      cubeMass a^J.length * fog a J (mark e) v := by
  have h0 := of_decide_eq_true (List.mem_filter.mp hb).2
  by_cases hz : ∃ w, shares I c w ∧ vol w e = 1
  · obtain ⟨w,hw,hwe⟩ := hz
    have links (i : Fin d) (hi : i∈J) : Link a b e i (mark e) :=
      letter_link ha (h v hv b hb i hi) (h w hw e (recorded he hwe) i hi)
    exact Nat.le_of_eq (intertwine hn links h0).symm
  · have hh (w : Window d) (hw : shares I c w) (_ : vol w b=1) : mark e w ≤ 0 := by
      have hwe : vol w e ≠ 1 := fun eq => hz ⟨w,hw,eq⟩
      simp [mark,hwe]
    have ht := echo_le a hj hv h0 hh
    simp only [echo,shake_const,Nat.mul_zero] at ht
    have hx : echo a b J (mark e) v = 0 := Nat.eq_zero_of_le_zero ht
    simp [hx]

theorem comparison {a : Nat} (ha : 1≤a) (h : Uniform L I c J) (hj : J⊆I) (hn : J.Nodup)
    {v : Window d} (hv : shares I c v) (hb : b∈L) (vb : vol v b=1) :
    fogMass a^J.length * echo a b J (fun w => (profit a L J w)^2) v ≤
      scale a^2 * (cubeMass a^J.length * fog a J (countAt L) v) := by
  have he := echo_le a hj hv vb (fun w _ hw => light_payment a J (recorded hb hw))
  have hp := total_le L _ _ (fun e he => reflect_mark ha h hj hn hv (recorded hb vb) he)
  rw [total_scale] at hp
  have hs : countAt L = fun w => total L (fun e => mark e w) := funext (fun w => (count_marks L w).symm)
  rw [hs,fog_total a J L mark]
  rw [echo_scale,echo_scale,echo_total a b J L (fun e w => gain a b e J*mark e w)] at he
  simp only [echo_scale] at he
  exact Nat.le_trans he (Nat.mul_le_mul_left _ hp)

end Ternary.Plover
