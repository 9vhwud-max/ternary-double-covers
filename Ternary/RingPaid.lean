import Ternary.RingFar

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}
variable {a : Fin 6} {M : Fin 5 → Fin 5}

private theorem bit22 (M : Fin 5 → Fin 5) (r : Fin 5) (a : Fin 6) :
    testAt M r a ≤ 1 := by
  unfold testAt test; (repeat' split) <;> decide

private theorem twice22 (M : Fin 5 → Fin 5) (all : ∀ i, M i ≠ 4) :
    ∃ r a s z, testAt M r a ≠ 0 ∧ testAt M s z ≠ 0 ∧ ¬ (r=s ∧ a=z) := by
  have u := scoreAt M
  simp only [miss,all,ite_false,sumI_zero,Nat.add_zero] at u
  obtain ⟨r,a,p⟩ : ∃ r a, testAt M r a ≠ 0 := by
    apply Classical.byContradiction;intro no
    have z (r a) : testAt M r a = 0 := Classical.byContradiction (fun q => no ⟨r,a,q⟩)
    simp only [fun r => funext (z r),sumI_zero] at u
    contradiction
  apply Classical.byContradiction;intro no
  have m (s z) : testAt M s z ≤ if s=r then (if z=a then 1 else 0) else 0 := by
    by_cases e : testAt M s z = 0
    · rw [e];exact Nat.zero_le _
    have h : r=s ∧ a=z := Classical.byContradiction fun v => no ⟨r,a,s,z,p,e,v⟩
    rw [←h.1,←h.2,ite_eq_left rfl,ite_eq_left rfl]
    exact bit22 M r a
  have n (s) : sumI (testAt M s) ≤ if s=r then 1 else 0 := by
    have l := sumI_mono (m s)
    split <;> rename_i e <;> simpa only [e,ite_true,ite_false,sumI_delta,sumI_zero] using l
  have t := sumI_mono n
  rw [sumI_delta] at t;omega

/-- Two radius-five heavy windows, distinct even before summing over centres. -/
theorem paid22 (h : Peak L x b c) (w : Wheel L x b f)
    (wide : ∀ i, WideAt L x b c (rot f i)) : Purse.PaidFar L x := by
  have m (i) := encode5 h (w.spin i) (wide i)
  let M := fun i => (m i).choose
  let Z := fun r a => (draw (w.spin r) c (digits a)).choose
  have j : Grid22 x b c f Z := fun r a => (draw (w.spin r) c (digits a)).choose_spec
  have mark (r a) (e : testAt M r a ≠ 0) : 4 ≤ count L (Z r a) := by
    apply positive22 (M:=fun i => M (r+i)) h (w.spin r) (j r)
    · intro i _;rw [rot_rot];exact (m _).choose_spec.2
    unfold testAt at e;split at e <;> first | contradiction | exact e
  obtain ⟨r,a,s,z,k,l,n⟩ := twice22 M (fun i => (m i).choose_spec.1)
  exact ⟨Z r a,Z s z,fun e => n (disjoint22 h w j k l e),
    far22 h (w.spin r) (j r a),mark r a k,far22 h (w.spin s) (j s z),mark s z l⟩

theorem rebate22 (h : Peak L x b c) (w : Wheel L x b f)
    (wide : ∀ i, WideAt L x b c (rot f i)) :
    Junction.bill L x = 24 ∧ 2 ≤ Purse.distance L x ∧
      Purse.farNet L x ≤ 30 := by
  have e := (extreme h.cov h.cap h.pair h.high h.rb h.rc h.qb h.qc).2.1
  have t : 21 < Junction.bill L x := by omega
  have p := paid22 h w wide
  exact ⟨e,Purse.two_hits t p,(Purse.peak_cost t p).1⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
