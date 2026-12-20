import Ternary.ActiveStrict

/-!
# Acyclic interactions of projected parities

A projection may have many odd values. What matters here is which
other projections can change on a line where the first one is odd.
-/
namespace Ternary.Active
open Lower Chart
variable {d : Nat} {L : List (Box d)}

private theorem mark_self (c : Window d) (b : Box d) (i : Fin d) (u : Cut) :
    markAt (put c i u) b i = markAt c b i := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change overlap c.1 b.1 * markAt (put c.2 i u) b.2 i =
        overlap c.1 b.1 * markAt c.2 b.2 i
      rw [ih]

theorem field_self (L : List (Box d)) (c : Window d) (i : Fin d) (u : Cut) :
    field L i (put c i u) = field L i c := by
  simp only [field, mark_self]

/-- The line sum of the four carries recovers the marked projection modulo two. -/
theorem line_carry (L : List (Box d)) (c : Window d) (i : Fin d) :
    allAt i (carry L) c % 2 = field L i c % 2 := by
  let g := fun (t : Fin d) => allAt i (fun w => term L w t) c
  have hg (t : Fin d) : g t % 2 = (field L i c * (if t=i then 1 else 0)) % 2 := by
    by_cases hn : t=i
    · subst t
      simp [g,allAt,sum4,sum3,term,axis_put_self,field_self]
    have he := field_line L c t i hn
    by_cases hx : axis c t = none
    · simp [g,allAt,sum4,sum3,term,axis_put_other _ _ _ _ (Ne.symm hn),hx,hn]
      simp only [sum3] at he
      omega
    · simp [g,allAt,sum4,sum3,term,axis_put_other _ _ _ _ (Ne.symm hn),hx,hn]
  have h := mod_sum hg
  rw [sumI_mul,sumI_delta,Nat.mul_one] at h
  simp only [g,allAt,sum4,sum3,sumI_add,carry] at h ⊢
  omega

theorem odd_line_mass (h : Double L) (c : Window d) (i : Fin d)
    (hi : field L i c % 2 = 1) : 6 ≤ allAt i (count L) c := by
  have hline := line_carry L c i
  have hc (u : Cut) : count L (put c i u) % 4 + 2*carry L (put c i u) = 2 :=
    carry_formula h _
  have := hc none
  have := hc (some 0)
  have := hc (some 1)
  have := hc (some 2)
  have hmod : allAt i (count L) c % 4 = 2 := by
    simp only [allAt,sum4,sum3] at *
    omega
  have cap (u : Cut) := (on_line h i c u)
  have := cap none
  have := cap (some 0)
  have := cap (some 1)
  have := cap (some 2)
  simp only [allAt,sum4,sum3] at *
  omega

/-- A partial partition into entire odd lines. Unmatched windows have even carry. -/
structure Routing (L : List (Box d)) where
  pick : Window d → Option (Fin d)
  skip : ∀ c, pick c = none → carry L c = 0
  odd : ∀ c i, pick c = some i → field L i c % 2 = 1
  line : ∀ c i, pick c = some i → ∀ u, pick (put c i u) = some i

theorem routed (h : Double L) (r : Routing L) : 3*2^d ≤ 2*L.length := by
  let W (i : Fin d) (c : Window d) := count L c * (if some i = r.pick c then 1 else 0)
  let V (c : Window d) := if r.pick c = none then count L c else 0
  have split : (fun c => V c + sumI (fun i => W i c)) = count L := by
    funext c
    cases e : r.pick c with
    | none => simp [V,W,e,sumI_zero]
    | some i => simp [V,W,e,sumI_mul,sumI_delta]
  have hpt (c : Window d) : 6 ≤ 4*V c + sumI (fun i => allAt i (W i) c) := by
    cases e : r.pick c with
    | none =>
      have hc : count L c % 4 + 2*carry L c = 2 := carry_formula h _
      rw [r.skip c e] at hc
      unfold V; rw [ite_eq_left e]; omega
    | some i =>
      have hsum := sumI_ge (fun j => allAt j (W j) c) i
      have he : allAt i (W i) c = allAt i (count L) c := by
        simp only [allAt,sum4,sum3,W,r.line c i e,ite_true,Nat.mul_one]
      rw [he] at hsum
      have := odd_line_mass h c i (r.odd c i e)
      omega
  have hs := census_mono 1 1 hpt
  have he := congrArg (census 1 1) split
  rw [census_const,census_add,census_mul,census_sumI 1 1 (fun i => allAt i (W i))] at hs
  simp only [average,sumI_mul] at hs
  rw [census_add,census_sumI 1 1 W,census_count] at he
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=d) (show 0<2 by decide))
  rw [← Nat.mul_assoc,Nat.mul_comm (2^d) 3,Nat.mul_assoc,← Nat.mul_pow]
  rw [← Nat.mul_assoc _ 2,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
  change 3*4^d ≤ 2*(2^d * L.length)
  change 6*4^d ≤ _ at hs
  omega

/-- Only changes along *odd* lines matter. Thus the condition is weaker
than requiring the whole dependence graph of the fields to be acyclic. -/
def changes (L : List (Box d)) (i j : Fin d) : Prop :=
  ∃ c u, field L i c % 2 = 1 ∧
    field L j (put c i u) % 2 ≠ field L j c % 2

def ranked (L : List (Box d)) (r : Fin d → Nat) : Prop :=
  ∀ i j, changes L i j → r i < r j

private theorem nat_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ n, P n ∧ ∀ m, P m → n ≤ m := by
  obtain ⟨n,hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, P m ∧ m < n
    · obtain ⟨m,hm,lt⟩ := e
      exact ih m lt hm
    exact ⟨n,hn,fun m hm => Nat.le_of_not_lt (fun hmn => e ⟨m,hm,hmn⟩)⟩

def first (L : List (Box d)) (r : Fin d → Nat) (c : Window d) (i : Fin d) :=
  field L i c % 2 = 1 ∧ ∀ j, field L j c % 2 = 1 →
    r i < r j ∨ (r i = r j ∧ i.val ≤ j.val)

theorem choose_first (r : Fin d → Nat) (c : Window d)
    (h : ∃ i, field L i c % 2 = 1) : ∃ i, first L r c i := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨m,⟨j,hj,ej⟩,hm⟩ := nat_min (fun n => ∃ t, field L t c % 2 = 1 ∧ r t = n)
    ⟨r i,i,hi,rfl⟩
  obtain ⟨n,⟨k,hk,ek,kn⟩,hn⟩ := nat_min
    (fun a => ∃ t, field L t c % 2 = 1 ∧ r t = m ∧ t.val = a) ⟨j.val,j,hj,ej,rfl⟩
  refine ⟨k,hk,?_⟩
  intro t ht
  have := hm (r t) ⟨t,ht,rfl⟩
  by_cases e : r t = m
  · have := hn t.val ⟨t,ht,e,rfl⟩
    omega
  omega

theorem no_field (c : Window d) (h : ¬∃ i, field L i c % 2 = 1) :
    carry L c = 0 := by
  have hn (t) : term L c t % 2 = (0:Nat)%2 := by
    have : field L t c % 2 ≠ 1 := fun e => h ⟨t,e⟩
    unfold term; split <;> omega
  have := mod_sum (g:=fun _ => 0) hn
  rw [sumI_zero] at this
  exact this

/-- Use a lowest-ranked odd projection, breaking ties by the axis number.
Changing its coordinate leaves it odd and cannot affect any competitor
of equal or lower rank. -/
theorem ranked_routing {r : Fin d → Nat} (hr : ranked L r) : Nonempty (Routing L) := by
  have assignment (c : Window d) : ∃ p : Option (Fin d),
      (p = none ∧ ¬∃ i, field L i c % 2 = 1) ∨ (∃ i, p = some i ∧ first L r c i) := by
    by_cases h : ∃ i, field L i c % 2 = 1
    · obtain ⟨i,hi⟩ := choose_first r c h
      exact ⟨some i,.inr ⟨i,rfl,hi⟩⟩
    · exact ⟨none,.inl ⟨rfl,h⟩⟩
  let p (c : Window d) := Classical.choose (assignment c)
  have hp (c : Window d) : (p c = none ∧ ¬∃ i, field L i c % 2 = 1) ∨
      (∃ i, p c = some i ∧ first L r c i) := Classical.choose_spec (assignment c)
  have selected (c : Window d) (i : Fin d) : p c = some i ↔ first L r c i := by
    rcases hp c with ⟨e,h⟩|⟨j,e,hj⟩
    · rw [e]; exact ⟨fun x => by contradiction,fun hi => (h ⟨i,hi.1⟩).elim⟩
    rw [e,Option.some.injEq]
    refine ⟨fun he => he ▸ hj,?_⟩
    intro hi
    have := hj.2 i hi.1
    have := hi.2 j hj.1
    omega
  refine ⟨p,?_,fun c i he => ((selected c i).mp he).1,?_⟩
  · intro c he
    rcases hp c with ⟨_,h⟩|⟨j,e,_⟩
    · exact no_field c h
    · rw [he] at e; contradiction
  · intro c i he u
    apply (selected _ _).mpr
    obtain ⟨hi,hmin⟩ := (selected c i).mp he
    refine ⟨by rw [field_self]; exact hi,?_⟩
    intro j hj
    by_cases h : field L j c % 2 = 1
    · exact hmin j h
    · exact .inl (hr i j ⟨c,u,hi,by omega⟩)

theorem ranked_bound (h : Double L) {r : Fin d → Nat} (hr : ranked L r) :
    3 * 2^d ≤ 2 * L.length := by
  obtain ⟨s⟩ := ranked_routing hr
  exact routed h s

theorem no_ranking (h : Double L) (small : L.length ≤ 2^d) :
    ¬∃ r, ranked L r := by
  rintro ⟨r,hr⟩
  have := ranked_bound h hr
  have := Nat.pow_pos (n:=d) (show 0<2 by decide)
  omega

/-- Reflexive transitive closure of the interaction graph. -/
inductive Path (L : List (Box d)) : Fin d → Fin d → Prop
  | nil (i) : Path L i i
  | step {i j k} : Path L i j → changes L j k → Path L i k

def hasCycle (L : List (Box d)) : Prop := ∃ i j, changes L i j ∧ Path L j i

/-- On an acyclic graph, strictly increase the number of ancestors. -/
theorem ranking_of_acyclic (ha : ¬ hasCycle L) : ∃ r, ranked L r := by
  classical
  let seen (i k : Fin d) := if Path L k i then 1 else 0
  refine ⟨fun i => sumI (seen i),?_⟩
  intro i j hij
  have hs := sumI_mono (fun k => show seen i k + (if k=j then 1 else 0) ≤ seen j k by
    by_cases e : k=j
    · subst k
      have no : ¬ Path L j i := fun p => ha ⟨i,j,hij,p⟩
      simp [seen,no,Path.nil]
    rw [ite_eq_right e,Nat.add_zero]
    by_cases p : Path L k i
    · simp [seen,p,Path.step p hij]
    · simp [seen,p])
  rw [sumI_add,sumI_delta] at hs
  exact hs

theorem cycle_required (h : Double L) (small : L.length ≤ 2^d) : hasCycle L := by
  exact Classical.byContradiction (fun ha => no_ranking h small (ranking_of_acyclic ha))

end Ternary.Active
