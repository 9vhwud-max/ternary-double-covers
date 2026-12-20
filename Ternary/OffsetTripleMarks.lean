import Ternary.OffsetTripleLine

/-! Mark every thin occurrence simultaneously; there is no disjointness
hypothesis on the supporting windows of two occurrences. -/
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart SupportCode
variable {d : Nat} {L : List (Box d)} {x : Window d}

def thinFee (b : Box d) : Nat := if pairs b = 0 then 4 else if pairs b = 1 then 3 else 0

private theorem per_box (L : List (Box d)) (x : Window d) (p : 2 ≤ crowd L x) (b : Box d) :
    thinFee b ≤ 3*sumI (fun i => vote L x i * (1-isPair (axis b i))) := by
  classical
  have s (i) : vote L x i ≤ vote L x i * (1-isPair (axis b i)) + isPair (axis b i) := by
    unfold vote; split <;> omega
  have := sumI_mono s
  rw [sumI_add,sumI_pairs] at this
  unfold crowd at p
  unfold thinFee; split <;> (try split) <;> omega

theorem receipt (h : Double L) (w : Five L) (x : Window d) :
    120+40*single L x+total L (fun b => oddHit x b * thinFee b) ≤
      sumI (fun i => debit L i x) + 2*(count L x * reserve L x) := by
  classical
  have cap : total L (fun b => oddHit x b * thinFee b) ≤ 4*count L x := by
    unfold count
    rw [←total_scale]
    apply total_le; intro b _
    rw [Nat.mul_comm (oddHit _ _)]
    apply Nat.mul_le_mul_right; unfold thinFee; split <;> (try split) <;> omega
  have z := pooled w x
  have e : sumI (fun i => debit L i x) = 2*sumI (fun i => pay L i x) +
      (40+4*count L x)*single L x*crowd L x +
      3*sumI (fun i => vote L x i * singleMarks L i x) := by
    simp only [debit,Nat.add_mul,Nat.mul_assoc,sumI_add,sumI_mul,crowd,
      Nat.mul_comm (singleMarks L _ _) (vote L x _),Nat.add_assoc]
  rw [e]
  by_cases tc : 2 ≤ crowd L x
  · have u := total_le L _ _ (fun b _ => Nat.mul_le_mul_left (oddHit x b) (per_box L x tc b))
    have a : sumI (fun i => vote L x i * singleMarks L i x) =
        total L (fun b => oddHit x b * sumI (fun i => vote L x i * (1-isPair (axis b i)))) := by
      simp only [singleMarks,←total_scale,sumI_swap,←sumI_mul]
      apply congrArg (total L); funext b; apply congrArg sumI; funext i; ac_rfl
    simp only [Nat.mul_left_comm (oddHit x _) 3,total_scale] at u
    rw [a]
    have io : reserve L x = 0 := by
      apply ite_eq_left
      apply Classical.byContradiction; intro no
      have f (i) : vote L x i = 0 := ite_eq_right (fun q => no ⟨i,q⟩)
      unfold crowd at tc; rw [funext f,sumI_zero] at tc; omega
    have so : single L x = 0 := ite_eq_right (by omega)
    rw [so]; omega
  by_cases q : ∃ i, serves L i x
  · have io : reserve L x = 0 := ite_eq_left q
    obtain ⟨i,e⟩ := q
    have := Refine.weight w e
    rw [show crowd L x = 1 by omega]
    by_cases n : count L x = 0
    · simp only [single,n,show ¬0<0 by omega, false_and,ite_false]; omega
    rw [show single L x = 1 from ite_eq_left (by omega)]; omega
  have s : single L x ≤ 1 := by unfold single; split <;> omega
  have io : reserve L x = 60 := ite_eq_right q
  have pos : 0 < count L x := by
    by_cases c : count L x = 0
    · obtain ⟨i,hi⟩ := live_at h c; exact (q ⟨i,hi⟩).elim
    omega
  have hh : count L x % 4 + 2*carry L x = 2 := carry_formula h x
  rw [io,Nat.mul_comm _ 60]; omega

theorem sum_extra (L : List (Box d)) (x : Window d) :
    sumI (fun i => extra L i x) + occupied L x * late L x ≤ late L x := by
  classical
  by_cases e : ∃ i, serves L i x ∧ count L x = 0 ∧ crowd L x = 1 ∧ Late L x
  · obtain ⟨i,_,z,o,p⟩ := e
    simp only [occupied,late,z,ite_true,ite_eq_left p,Nat.zero_mul,Nat.add_zero,←o]
    apply sumI_mono
    intro j; by_cases q : serves L j x <;> simp [vote,q,extra,z,o,p]
  have f (i) : extra L i x = 0 := ite_eq_right (fun q => e ⟨i,q⟩)
  simp [f,sumI_zero,occupied]; split <;> simp

theorem all_marks (h : Double L) (w : Five L) :
    1080*4^d + 8*census 1 1 (single L) + 9*(2^d * total L thinFee) ≤
      1080*(2^d*L.length) + 18*pureCost L := by
  let Q (i : Fin d) (x : Window d) := count L x * pay L i x
  have row (i : Fin d) : census 1 1 (debit L i) ≤
      2*census 1 1 (Q i) + 2*census 1 1 (bill L i) + 12*census 1 1 (extra L i) := by
    have hs := census_mono 1 1 (marked_line h w i)
    rw [census_add,census_add,census_mul,census_mul,census_mul,average,average,average,average] at hs
    unfold Q; omega
  have whole := sumI_mono row
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,←census_sumI 1 1 (debit L),
    ← census_sumI 1 1 Q,←census_sumI 1 1 (bill L),←census_sumI 1 1 (extra L)] at whole
  have hr := census_mono 1 1 (receipt h w)
  rw [census_add,census_add,census_const,census_mul,census_total 1 1 L
    (fun x b => oddHit x b * thinFee b),census_add,census_mul] at hr
  have f (b : Box d) : census 1 1 (fun x => oddHit x b * thinFee b) = 2^d*thinFee b := by
    simp only [Nat.mul_comm _ (thinFee b),census_mul,odd_count]
  simp only [f,total_scale,show 1+3*1=4 by decide] at hr
  have q : census 1 1 (fun x => sumI (fun i => Q i x)) +
      census 1 1 (fun x => count L x * reserve L x) = 60*(2^d * L.length) := by
    have a (x) : sumI (fun i => Q i x) + count L x*reserve L x = 60*count L x := by
      unfold Q
      rw [sumI_mul,←Nat.mul_add,Nat.add_comm _ (reserve L _),pooled w,Nat.mul_comm]
    rw [←census_add,funext a,census_mul,census_count]
  have extra_limit := census_mono 1 1 (sum_extra L)
  rw [census_add] at extra_limit
  have b := census_mono 1 1 (late_single L)
  have l := late_occupied h w
  have a := census_mono 1 1 (split_bill h w)
  rw [census_add,census_add,census_mul,census_mul] at a
  unfold pureCost
  omega

end Ternary.Active.Refine.Foot.Offset
