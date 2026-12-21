import Ternary.RingPaid

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d}
variable {a : Fin 6} {M : Fin 5 → Fin 5}

open Purse
private theorem entry (f : Window d → Nat) (x : Window d) :
    f x ≤ census 1 1 f := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    rw [census]
    apply Nat.le_trans _ (ih _ x)
    simp only [Nat.one_mul]
    have cs : ∀ a : Cut, a = none ∨ a = some 0 ∨ a = some 1 ∨ a = some 2 := by
      intro a; cases a with
      | none => exact .inl rfl
      | some v => simp; omega
    rcases cs u with rfl|rfl|rfl|rfl <;> omega

def Book (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (M : Fin 5 → Fin 5) := ∀ i, M i ≠ 4 → CodeAt L x b c (rot f i) (M i)

private theorem cap22 {Z : Fin 5 → Fin 6 → Window d} (h : Peak L x b c)
    (w : Wheel L x b f) (j : Grid22 x b c f Z) (q : Book L x b c f M) (y : Window d) :
    sumI (fun r => sumI (fun a => if Z r a = y then testAt M r a else 0)) ≤
      dark L y * winners L y x := by
  let B := fun r a => if Z r a = y then testAt M r a else 0
  by_cases z : ∃ r a, B r a ≠ 0
  case neg =>
    have zero (r a) : B r a = 0 := Classical.byContradiction (fun p => z ⟨r,a,p⟩)
    change sumI (fun r => sumI (B r)) ≤ _
    simp only [fun r => funext (zero r),sumI_zero,Nat.zero_le]
  obtain ⟨r,a,p⟩ := z
  unfold B at p;split at p <;> try contradiction
  rename_i e;subst y
  have high : 21 < Junction.bill L x := by
    rw [(extreme h.cov h.cap h.pair h.high h.rb h.rc h.qb h.qc).2.1];decide
  have heavy : 4 ≤ count L (Z r a) := by
    apply positive22 (M:=fun i => M (r+i)) h (w.spin r) (j r)
    · intro i;rw [rot_rot];exact q _
    unfold testAt at p;split at p <;> first | contradiction | exact p
  have far := far22 h (w.spin r) (j r a)
  have m (s z) : B s z ≤ if s=r then (if z=a then 1 else 0) else 0 := by
    unfold B;split
    · rename_i e
      by_cases l : testAt M s z = 0
      · rw [l];exact Nat.zero_le _
      have t := disjoint22 h w j l p e
      rw [t.1,t.2,ite_eq_left rfl,ite_eq_left rfl]
      unfold testAt test; (repeat' split) <;> decide
    exact Nat.zero_le _
  have n (s) : sumI (B s) ≤ if s=r then 1 else 0 := by
    have l := sumI_mono (m s)
    split <;> rename_i e <;> simpa only [e,ite_true,ite_false,sumI_delta,sumI_zero] using l
  have t := sumI_mono n
  rw [sumI_delta] at t
  simp only [dark,winners,ite_eq_left heavy,ite_eq_left (And.intro high far),Nat.one_mul]
  exact t

theorem count22 (h : Peak L x b c) (w : Wheel L x b f) (q : Book L x b c f M) :
    sumI (fun i => sumI (testAt M i)) ≤ distance L x := by
  let Z := fun r a => (draw (w.spin r) c (digits a)).choose
  have j : Grid22 x b c f Z := fun r a => (draw (w.spin r) c (digits a)).choose_spec
  have u := census_mono 1 1 (cap22 h w j q)
  simp only [census_sumI] at u
  refine Nat.le_trans (sumI_mono ?_) u
  intro r;apply sumI_mono;intro a
  exact Nat.le_trans (by simp) (entry _ (Z r a))

theorem partial22 (h : Peak L x b c) (w : Wheel L x b f) :
    wideCount L x b c f ≤ 3 + distance L x := by
  have get (i) : ∃ k : Fin 5, (k ≠ 4 → CodeAt L x b c (rot f i) k) ∧
      flag (WideAt L x b c (rot f i)) + miss k = 1 := by
    by_cases p : WideAt L x b c (rot f i)
    · obtain ⟨k,m,q⟩ := encode5 h (w.spin i) p
      exact ⟨k,fun _ => q,by simp [flagged p,miss,m]⟩
    exact ⟨4,fun no => (no rfl).elim,by simp [flag,p,miss]⟩
  let M := fun i => (get i).choose
  have q : Book L x b c f M := fun i => (get i).choose_spec.1
  have z : wideCount L x b c f + sumI (fun i => miss (M i)) = 5 := by
    unfold wideCount;rw [←sumI_add]
    have eq (i) : flag (WideAt L x b c (rot f i)) + miss (M i) = 1 := (get i).choose_spec.2
    simp only [eq];rfl
  have := scoreAt M
  have := count22 h w q
  omega

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
