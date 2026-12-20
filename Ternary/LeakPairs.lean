import Ternary.LeakBlock

/-! The two sets used in a crossing can be individual parts, not a
part and its complement. Thus no global component-size bound is needed.
Only each part's own intersection with one component is capped at five. -/
namespace Ternary.Active.Refine.Cascade.Leak
open Lower Chart Outer Block
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n}

abbrev Plan (n : Nat) := (Fin n → Nat) → Fin n × Fin n

def Both (f : Fin n → Nat) (p : Fin n × Fin n) :=
  p.1 ≠ p.2 ∧ f p.1 = 1 ∧ f p.2 = 1

def Valid (L : List (Box d)) (c : Fin d → Fin n) (pick : Plan n) :=
  ∀ x, manyOn (sig L c x) ≠ 0 → Both (sig L c x) (pick (sig L c x))

theorem plan_exists (L : List (Box d)) (c : Fin d → Fin n) (pos : 0 < n) :
    ∃ pick, Valid L c pick := by
  let k : Fin n := ⟨0,pos⟩
  let pick (f : Fin n → Nat) := if h : ∃ p, Both f p then Classical.choose h else (k,k)
  refine ⟨pick,?_⟩
  intro x m
  have somePart : ∃ a, chosen (sig L c x) a ≠ 0 := by
    apply Classical.byContradiction; intro no
    have z (a) : chosen (sig L c x) a = 0 := Classical.byContradiction fun p => no ⟨a,p⟩
    have b := chosen_sum L c x
    rw [funext z,sumI_zero] at b
    exact m b.symm
  obtain ⟨a,q⟩ := somePart
  obtain ⟨u,v⟩ := chosen_pair _ _ _ _ q
  obtain ⟨i,m,t⟩ : ∃ i, rest c a i ∧ field L i x % 2 = 1 := by
    unfold active at v; split at v
    · assumption
    contradiction
  have h : ∃ p, Both (sig L c x) p :=
    ⟨(a,c i),Ne.symm m,u,(sig_off _ _ _ _).mpr ⟨i,rfl,t⟩⟩
  simpa only [pick,dite_eq_left h] using Classical.choose_spec h

noncomputable def pairMiss (L : List (Box d)) (c : Fin d → Fin n) (pick : Plan n)
    (x : Window d) :=
  manyOn (sig L c x) * miss L (piece c (pick (sig L c x)).1) (piece c (pick (sig L c x)).2) x

/-- One fixed bad-window list works for every part-pair selection. -/
noncomputable def anyMiss (L : List (Box d)) (c : Fin d → Fin n) (x : Window d) :=
  if ∃ p, Both (sig L c x) p ∧ miss L (piece c p.1) (piece c p.2) x = 1 then 1 else 0

theorem pair_control {pick : Plan n} (valid : Valid L c pick) (x : Window d) :
    pairMiss L c pick x ≤ anyMiss L c x := by
  unfold pairMiss
  by_cases a : manyOn (sig L c x) = 0
  · simp [a]
  let p := pick (sig L c x)
  have e : manyOn (sig L c x) = 1 := by unfold manyOn at a ⊢; split at a <;> simp_all
  rw [e,Nat.one_mul]
  by_cases b : miss L (piece c p.1) (piece c p.2) x = 1
  · have h : anyMiss L c x = 1 := ite_eq_left ⟨p,valid x a,b⟩
    exact Nat.le_of_eq (b.trans h.symm)
  unfold miss at b ⊢
  split
  · rename_i y; exact False.elim (b (ite_eq_left y))
  exact Nat.zero_le _

private noncomputable def tag (p : Plan n) (f : Fin n → Nat) (i j : Fin n) :=
  if i=(p f).1 ∧ j=(p f).2 then manyOn f else 0

private theorem collapse (p : Plan n) (g : Fin n → Fin n → Window d → Nat) :
    sumI (fun i => sumI (fun j => subtotal (fun x => tag p (sig L c x) i j) (g i j))) =
    census 1 1 (fun x => manyOn (sig L c x) * g (p (sig L c x)).1 (p (sig L c x)).2 x) := by
  let F (i j) (x) := tag p (sig L c x) i j * g i j x
  have swap (i) : sumI (fun j => census 1 1 (F i j)) =
      census 1 1 (fun x => sumI (fun j => F i j x)) :=
    (census_sumI 1 1 (F i)).symm
  change sumI (fun i => sumI (fun j => census 1 1 (F i j))) = _
  simp only [swap]
  rw [←census_sumI 1 1 (fun i x => sumI (fun j => F i j x))]
  apply congrArg (census 1 1)
  funext x
  let y := p (sig L c x)
  have e (i j) : F i j x =
      (manyOn (sig L c x) * g y.1 y.2 x * (if i=y.1 then 1 else 0)) *
        (if j=y.2 then 1 else 0) := by
    unfold F tag
    change (if i=y.1 ∧ j=y.2 then _ else _) * _ = _
    by_cases a : i=y.1 <;> by_cases b : j=y.2 <;> simp [a,b]
  simp only [e,sumI_mul,sumI_delta,Nat.mul_one]
  rfl

theorem pair_price (cov : Double L) (w : PartWidth L c) (loc : LocalBits L c)
    {pick : Plan n} (valid : Valid L c pick) :
    622*V L c manyOn ≤ 605*N L c manyOn + 132*census 1 1 (pairMiss L c pick) := by
  let F (i j) (x) := tag pick (sig L c x) i j
  let G (i j) := miss L (piece c i) (piece c j)
  have act {i j x} (m : F i j x ≠ 0) : i ≠ j ∧ sig L c x i = 1 ∧ sig L c x j = 1 := by
    unfold F tag at m; split at m
    · rename_i e
      rw [e.1,e.2]
      exact valid x m
    contradiction
  have row (i j) :
      622*subtotal (F i j) (fun _ => 1) ≤
        605*subtotal (F i j) (count L) + 132*subtotal (F i j) (G i j) := by
    by_cases ij : i=j
    · have z (x) : F i j x = 0 := Classical.byContradiction fun m => (act m).1 ij
      simp [subtotal,z,census_const]
    have h : subtotal (F i j) (fun _ => 1) = census 1 1 (F i j) := by simp [subtotal]
    rw [h]
    apply Leak.joint cov (w i) (w j)
    · exact fun _ a b => ij (Eq.trans (Eq.symm b) a)
    · exact fun _ _ a u => by simp only [F,sig_move loc a.2.1 u]
    · exact fun _ _ a u => by simp only [F,sig_move loc a.2.1 u]
    exact fun _ m => (act m).2.1
  have e := sumI_mono fun i => sumI_mono (row i)
  simp only [sumI_add,sumI_mul] at e
  unfold F at e
  rw [collapse (L:=L) (c:=c) pick (fun _ _ _ => 1),
    collapse (L:=L) (c:=c) pick (fun _ _ => count L),collapse (L:=L) (c:=c) pick G] at e
  unfold pairMiss
  simpa only [V,N,subtotal,Nat.mul_one,G] using e

theorem paired (cov : Double L) (pos : 0 < n) (w : PartWidth L c)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7)
    {pick : Plan n} (valid : Valid L c pick) :
    3038*4^d ≤ 3025*(2^d * L.length) + 660*census 1 1 (pairMiss L c pick) :=
  Leak.settle cov pos w loc sz (pair_price cov w loc valid)

theorem pair_budget (cov : Double L) (pos : 0 < n) (w : PartWidth L c)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7)
    {pick : Plan n} (valid : Valid L c pick)
    (allowed : 660*census 1 1 (pairMiss L c pick) ≤ 13*4^d) :
    2^d ≤ L.length := by
  have := paired cov pos w loc sz valid
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]; omega

theorem pair_uniform (cov : Double L) (pos : 0 < n) (w : PartWidth L c)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7)
    (allowed : 660*census 1 1 (anyMiss L c) ≤ 13*4^d) :
    2^d ≤ L.length := by
  obtain ⟨p,e⟩ := plan_exists L c pos
  exact Leak.pair_budget cov pos w loc sz e
    (Nat.le_trans (Nat.mul_le_mul_left _ (census_mono 1 1 (pair_control e))) allowed)

theorem five_parts (cov : Double L) (pos : 0 < n) (loc : LocalBits L c)
    (sz : ∀ k, size (rest c k) ≤ 5)
    (allowed : 660*census 1 1 (anyMiss L c) ≤ 13*4^d) :
    2^d ≤ L.length :=
  pair_uniform cov pos (width_by_size L sz) loc (fun k => Nat.le_trans (sz k) (by decide)) allowed

end Ternary.Active.Refine.Cascade.Leak
