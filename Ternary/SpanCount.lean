import Ternary.SpanKey

namespace Ternary.Active.Refine.Foot.Offset.Front.HubBox
open Chart Lower Corner Cascade RG SupportCode Carrier Junction
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x : Window d}
  {b c t : Box d}

variable {f : Fin 5 → Fin d} {r s : Fin 5} {y : Window d} {u : Box d}
  {a : Fin 6} {M : Fin 5 → Fin 5}

private theorem inkOne (m : t ∈ atPoint L x) (i : Fin d) :
    edge (axis t i) (switch (axis t i) (axis x i)) = 1 := by
  have q := at_side (Free.Cross.move m i) i
  unfold Chart.flip at q;rw [axis_put_self] at q;exact q

private theorem anchor22 {Y : Fin 6 → Window d} (h : Peak L x b c) (w : Wheel L x b f)
    (p : ∀ a, Plot x b c f (digits a) (Y a)) (na : a ≠ 2) (nb : a ≠ 3) :
    ∃ t, t ∈ atPoint L (Y a) ∧ ∀ r u, Key x u (rot f r) → u ≠ t := by
  obtain ⟨y,z⟩ := draw w c (stripe 0)
  let v := fun i : Fin 3 => if i=0 then y else if i=1 then Y 0 else Y 1
  have q : Bar x b c f v := by
    intro i
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
    · exact z
    · exact p 0
    exact p 1
  obtain ⟨⟨t,l,_,mt⟩,⟨s,k,_,ms⟩⟩ := q.seeds h w
  have fresh0 (r) (u) (m : Key x u (rot f r)) : u ≠ b ∧ u ≠ c := by
    exact ⟨m.notB h.pair,m.notB h.pair.swap⟩
  rcases (show a=0 ∨ a=1 ∨ a=4 ∨ a=5 by omega) with rfl|rfl|rfl|rfl
  · exact ⟨t,mt,fun r u m => m.old (w.spin r) l⟩
  · exact ⟨s,ms,fun r u m => m.old (w.spin r) k⟩
  · exact ⟨b,(p 4).hit (Carrier.marked.mp h.pair.2.1).1 (fun i _ => at_side h.pair.2.1 i)
      (fun i => inkOne h.pair.2.1 _),fun r u m => (fresh0 r u m).1⟩
  exact ⟨c,(p 5).hit (Carrier.marked.mp h.pair.2.2.1).1 (fun i _ => at_side h.pair.2.2.1 i)
    (fun i => inkOne h.pair.2.2.1 _),fun r u m => (fresh0 r u m).2⟩

private theorem pairMatch (A B : Fin 5 → Fin 5)
    (p : 2 ≤ val1 (A 0) (B 0) + val1 (A 1) (B 1) + val1 (A 2) (B 2) +
       val1 (A 3) (B 3) + val1 (A 4) (B 4)) :
    ∃ i j, i ≠ j ∧ A i=B i ∧ A j=B j := by
  obtain ⟨i,e⟩ : ∃ i, A i=B i := by
    apply Classical.byContradiction;intro no
    have z (i) : A i ≠ B i := fun q => no ⟨i,q⟩
    simp [val1,z] at p
  apply Classical.byContradiction;intro no
  have l (j) : val1 (A j) (B j) ≤ if j=i then 1 else 0 := by
    unfold val1
    split <;> split <;> first | decide | exact (no ⟨i,j,by grind,e,by assumption⟩).elim
  have u := sumI_mono l
  rw [sumI_delta] at u
  change val1 (A 0) (B 0) + (val1 (A 1) (B 1) + (val1 (A 2) (B 2) +
       (val1 (A 3) (B 3) + (val1 (A 4) (B 4) + 0)))) ≤ 1 at u
  omega

theorem marked22 {Y : Fin 6 → Window d} (h : Peak L x b c) (w : Wheel L x b f)
    (p : ∀ a, Plot x b c f (digits a) (Y a))
    (m : ∀ i, M i ≠ 4 → Panel L x b c (rot f i) (M i))
    (q : test a (M 0) (M 1) (M 2) (M 3) (M 4) ≠ 0) :
    4 ≤ count L (Y a) := by
  have get (i) (e : M i = desired a i) := panelHit (p a) (r:=i)
    (e ▸ m i (by rw [e]; unfold desired hitCode; split <;> split <;> decide))
  have three (e : M 1 = desired a 1) (l : M 3 = desired a 3) (n : M 4 = desired a 4) :
      4 ≤ count L (Y a) := by
    obtain ⟨t,b1,mt⟩ := get 1 e
    obtain ⟨u,b2,mu⟩ := get 3 l
    obtain ⟨v,b3,mv⟩ := get 4 n
    exact triple4 h.cov mt mu mv (b1.diff b2 (by decide))
      (b1.diff b3 (by decide)) (b2.diff b3 (by decide))
  unfold test at q
  split at q
  · subst a;split at q <;> try contradiction
    rename_i eq; exact three eq.1 eq.2.1 eq.2.2
  rename_i na
  split at q
  · subst a;split at q <;> try contradiction
    rename_i eq; exact three eq.1 eq.2.1 eq.2.2
  rename_i nb
  split at q <;> try contradiction
  rename_i n
  obtain ⟨i,j,ne,u,v⟩ := pairMatch M (desired a) n
  obtain ⟨t,bt,mt⟩ := get i u
  obtain ⟨s,bs,ms⟩ := get j v
  obtain ⟨e,me,old⟩ := anchor22 h w p na nb
  exact triple4 h.cov mt ms me (bt.diff bs ne) (old i t bt) (old j s bs)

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

def PanelBook (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d)
    (M : Fin 5 → Fin 5) := ∀ i, M i ≠ 4 → Panel L x b c (rot f i) (M i)

private theorem capPanel {Z : Fin 5 → Fin 6 → Window d} (h : Peak L x b c)
    (w : Wheel L x b f) (j : Grid22 x b c f Z) (q : PanelBook L x b c f M) (y : Window d) :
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
    apply marked22 (M:=fun i => M (r+i)) h (w.spin r) (j r)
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

theorem rows22 (h : Peak L x b c) (w : Wheel L x b f) (q : PanelBook L x b c f M) :
    sumI (fun i => sumI (testAt M i)) ≤ distance L x := by
  let Z := fun r a => (draw (w.spin r) c (digits a)).choose
  have j : Grid22 x b c f Z := fun r a => (draw (w.spin r) c (digits a)).choose_spec
  have u := census_mono 1 1 (capPanel h w j q)
  simp only [census_sumI] at u
  refine Nat.le_trans (sumI_mono ?_) u
  intro r;apply sumI_mono;intro a
  exact Nat.le_trans (by simp) (entry _ (Z r a))

noncomputable def spans (L : List (Box d)) (x : Window d) (b c : Box d) (f : Fin 5 → Fin d) :=
  sumI fun i => flag (Spans L x b c (rot f i))

theorem flex22 (h : Peak L x b c) (w : Wheel L x b f) :
    spans L x b c f ≤ 3 + distance L x := by
  have get (i) : ∃ k : Fin 5, (k ≠ 4 → Panel L x b c (rot f i) k) ∧
      flag (Spans L x b c (rot f i)) + miss k = 1 := by
    by_cases p : Spans L x b c (rot f i)
    · have ok := flagged p
      obtain ⟨k,m,q⟩ := p
      exact ⟨k,fun _ => ⟨m,q⟩,by simp [ok,miss,m]⟩
    exact ⟨4,fun no => (no rfl).elim,by simp [flag,p,miss]⟩
  let M := fun i => (get i).choose
  have q : PanelBook L x b c f M := fun i => (get i).choose_spec.1
  have z : spans L x b c f + sumI (fun i => miss (M i)) = 5 := by
    unfold spans;rw [←sumI_add]
    have eq (i) : flag (Spans L x b c (rot f i)) + miss (M i) = 1 := (get i).choose_spec.2
    simp only [eq];rfl
  have := scoreAt M
  have := rows22 h w q
  omega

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
theorem two22 (h : Peak L x b c) (w : Wheel L x b f)
    (wide : ∀ i, Spans L x b c (rot f i)) : Purse.PaidFar L x := by
  have m (i) := wide i
  let M := fun i => (m i).choose
  let Z := fun r a => (draw (w.spin r) c (digits a)).choose
  have j : Grid22 x b c f Z := fun r a => (draw (w.spin r) c (digits a)).choose_spec
  have mark (r a) (e : testAt M r a ≠ 0) : 4 ≤ count L (Z r a) := by
    apply marked22 (M:=fun i => M (r+i)) h (w.spin r) (j r)
    · intro i _;rw [rot_rot];exact (m _).choose_spec
    unfold testAt at e;split at e <;> first | contradiction | exact e
  obtain ⟨r,a,s,z,k,l,n⟩ := twice22 M (fun i => (m i).choose_spec.1)
  exact ⟨Z r a,Z s z,fun e => n (disjoint22 h w j k l e),
    far22 h (w.spin r) (j r a),mark r a k,far22 h (w.spin s) (j s z),mark s z l⟩

end Ternary.Active.Refine.Foot.Offset.Front.HubBox
