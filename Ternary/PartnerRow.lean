import Ternary.PartnerCost

/-! A row of the partner calculation for one participant b of a trial.
The directed triangle ends are even; they use only differing directions
and never consume an edge internal to a class. -/
namespace Ternary.Active.Refine.Foot.Partner
open Lower Chart SupportCode
variable {d : Nat} {B : List (Box 5)} {J : Mask}

private theorem even_census (f : Window d → Nat) (h : ∀ x, f x % 2 = 0) :
    census 1 1 f % 2 = 0 := by
  induction d with
  | zero => exact h ()
  | succ n ih =>
    rw [census]
    apply ih
    intro x
    have := h (none,x); have := h (some 0,x); have := h (some 1,x); have := h (some 2,x)
    omega

private theorem parity (f : Window d → Nat) (i : Fin d) (h : ∀ x, allAt i f x % 2 = 0) :
    census 1 1 f % 2 = 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [census]
      apply even_census
      intro x
      simp only [Nat.one_mul]
      exact h (none,x)
    | succ j =>
      have row (u : Cut) : census 1 1 (fun x => f (u,x)) % 2 = 0 :=
        ih _ j (fun x => h (u,x))
      have := row none; have := row (some 0); have := row (some 1); have := row (some 2)
      rw [census]; simp only [Nat.one_mul,census_add]
      omega

noncomputable def mark (B : List (Box 5)) (J : Mask) (b : Box 5) (i : Fin 5) (x : Window 5) : Nat := by
  classical
  exact if Triangle B J x i then oddHit x b else 0

noncomputable def score (B : List (Box 5)) (J : Mask) (b : Box 5) := ends (mark B J b)

theorem triangle_line (B : List (Box 5)) (J : Mask) (x : Window 5) (i : Fin 5) (u : Cut) :
    Triangle B J (put x i u) i ↔ Triangle B J x i := by
  simp only [Triangle,allAt,sum4,sum3,put_twice]

private theorem score_even (B : List (Box 5)) (J : Mask) (b : Box 5) :
    score B J b % 2 = 0 := by
  have e (i) : census 1 1 (mark B J b i) % 2 = 0 := by
    apply parity _ i
    intro x
    by_cases p : Triangle B J x i
    · have same (u) : mark B J b i (put x i u) = oddHit (put x i u) b := by
        simp [mark,triangle_line,p]
      simp only [allAt,sum4,sum3,same]
      exact Corner.odd_parity _ _ _
    have none (u) : mark B J b i (put x i u) = 0 := by
      simp [mark,triangle_line,p]
    simp [allAt,sum4,sum3,none]
  rw [score,exchange]
  have q := mod_sum (f:=fun i => census 1 1 (mark B J b i)) (g:=fun _ => 0) e
  rw [sumI_zero] at q
  exact q

def pay (s : Mask) (b c : Box 5) (i : Fin 5) (x : Window 5) := delta b c i * colour s c x

private theorem pays (s : Mask) (b c : Box 5) : ends (pay s b c) = debit s b c := by
  rw [exchange,debit,load,Nat.mul_comm]
  unfold pay
  simp only [census_mul,Nat.mul_comm _ (census 1 1 _),sumI_mul]
  rfl

private theorem packed (s : Mask) (b c : Box 5) (i : Fin 5) (x) :
    pay s b c i x + inside s b c i x ≤ colour s c x := by
  by_cases e : axis b i = axis c i
  · simpa [pay,inside,delta,same,e] using full_le (colour s c) i x
  simp [pay,inside,delta,same,e]

private theorem marked {b : Box 5} {x : Window 5} {i : Fin 5}
    (m : Triangle B J x i) (hit : oddHit x b = 1) : allAt i (hits J b) x = 2 := by
  have a := Corner.odd_parity x b i
  have p : oddHit x b ≤ allAt i (fun y => oddHit y b) x := by
    obtain ⟨_,_,_,_,_,r⟩ := arrange (fun _ => 0) (axis x i)
    rw [allAt,←r,put_back]; omega
  have u := block_odd b i x
  have eq : allAt i (hits J b) x = allAt i (fun y => oddHit y b) x := by
    simp only [allAt,sum4,sum3,hits,m.1,Nat.one_mul]
  omega

private theorem col_total {b : Box 5} {L : List (Box 5)} (t : Trial B J)
    (splitB : ∀ x, count B x = oddHit x b + count L x) (x : Window 5) :
    total L (fun c => colour (hits J b) c x) = hits J b x := by
  unfold colour; rw [total_scale]
  change hits J b x * count L x = _
  by_cases v : hits J b x = 0
  · simp [v]
  have j : J x = 1 := by
    have := t.binary x
    have : J x ≠ 0 := fun e => v (by simp [hits,e])
    omega
  have b1 : oddHit x b = 1 := by
    have := hitbit b x
    have : oddHit x b ≠ 0 := fun e => v (by simp [hits,e])
    omega
  have := t.mass x j
  have := splitB x
  rw [show count L x = 1 by omega,Nat.mul_one]

private theorem pointwise {b : Box 5} {L : List (Box 5)} (t : Trial B J)
    (splitB : ∀ x, count B x = oddHit x b + count L x)
    (rest : ∀ c ∈ B, c ≠ b → c ∈ L) (x : Window 5) (i : Fin 5) :
    mark B J b i x ≤ total L (fun c => pay (hits J b) b c i x) ∧
    mark B J b i x + total L (fun c => inside (hits J b) b c i x) ≤ full (hits J b) i x := by
  have tab := total_le L _ _ (fun c _ => packed (hits J b) b c i x)
  rw [total_plus,col_total t splitB] at tab
  have key (h : mark B J b i x ≠ 0) :
      allAt i (hits J b) x = 2 ∧ mark B J b i x ≤ total L (fun c => pay (hits J b) b c i x) := by
    have m : Triangle B J x i := Classical.byContradiction fun n => h (by simp [mark,n])
    have j := m.1 (axis x i)
    rw [put_back] at j
    have hit : oddHit x b = 1 := by
      have := hitbit b x
      simp [mark,m] at h
      omega
    have mass := t.mass x j
    have := splitB x
    obtain ⟨c,hc,v,e⟩ := positive_pair t x i m (by omega) b hit
    have mem := rest c hc (fun q => e (q ▸ rfl))
    refine ⟨marked m hit,?_⟩
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    rw [eq]
    simp only [total,List.map_append,List.map_cons,List.sum_append,List.sum_cons,mark,
      m,ite_true,pay,delta,e,ite_false,colour,hits,j,hit,v,Nat.one_mul]
    omega
  have z : mark B J b i x ≤ total L (fun c => pay (hits J b) b c i x) := by
    by_cases h : mark B J b i x = 0
    · omega
    exact (key h).2
  refine ⟨z,?_⟩
  by_cases a : allAt i (hits J b) x = 2
  · rw [full,ite_eq_left a]; omega
  have v : mark B J b i x = 0 := Classical.byContradiction fun h => a (key h).1
  have right (c : Box 5) : inside (hits J b) b c i x = 0 := by
    have upper := block_odd b i x
    have lo := block_le (col_le (hits J b) c) i x
    have hi := block_le (fun y => Nat.le_trans (Nat.mul_le_mul_right (oddHit y b) (t.binary y))
      (Nat.le_of_eq (Nat.one_mul _))) i x
    change allAt i (hits J b) x ≤ allAt i (fun y => oddHit y b) x at hi
    have off : allAt i (colour (hits J b) c) x ≠ 2 := by omega
    simp [inside,full,off]
  simp [v,right,total_const]

theorem distributed (L : List (Box 5)) (f : Box 5 → Edge) :
    ends (fun i x => total L (fun c => f c i x)) = total L (fun c => ends (f c)) := by
  unfold ends
  have d (x) : sumI (fun i => total L (fun c => f c i x)) =
      total L (fun c => sumI (fun i => f c i x)) :=
    sumI_swap L (fun i c => f c i x)
  simp only [d]
  exact census_total 1 1 L (fun x c => sumI (fun i => f c i x))

theorem monotone {f g : Edge} (h : ∀ x i, f i x ≤ g i x) : ends f ≤ ends g :=
  census_mono 1 1 fun x => sumI_mono (h x)

theorem row (t : Trial B J) (lim : B.length ≤ 8) (b : Box 5) (m : b ∈ B) :
    3*score B J b ≤ 7*area J b+44 := by
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  let L := l++r
  have len : L.length ≤ 7 := by simp [eq] at lim; simp [L]; omega
  have splitB (x) : count B x = oddHit x b + count L x := by
    rw [eq]; simp only [L,count,total,List.map_append,List.map_cons,List.sum_append,List.sum_cons]
    omega
  have rest (c) (hc : c ∈ B) (ne : c ≠ b) : c ∈ L := by
    simpa [eq,L,ne] using hc
  have left := pointwise t splitB rest
  have hs (x) : hits J b x ≤ oddHit x b :=
    Nat.le_trans (Nat.mul_le_mul_right _ (t.binary x)) (Nat.le_of_eq (Nat.one_mul _))
  refine cost hs (t.footprints b m).2 len (score_even B J b) ?_ ?_ ?_
  · unfold load
    rw [←census_total 1 1 L (fun x c => colour (hits J b) c x)]
    exact congrArg (census 1 1) (funext (col_total t splitB))
  · rw [show debit (hits J b) b = (fun c => ends (pay (hits J b) b c)) from
      (funext (pays (hits J b) b)).symm,←distributed L (pay (hits J b) b)]
    exact monotone fun x i => (left x i).1
  unfold credit
  rw [←distributed L (inside (hits J b) b)]
  have z := monotone (f:=fun i x => mark B J b i x +
    total L (fun c => inside (hits J b) b c i x)) (g:=full (hits J b)) fun x i => (left x i).2
  unfold ends at z
  simp only [sumI_add,census_add] at z
  exact z

end Ternary.Active.Refine.Foot.Partner
