import Ternary.CarrierDistinct

/-! Route on the second rank conditional on *two* tied first directions.
These payments are disjoint from the earlier single-direction relay. -/
namespace Ternary.Active.Refine.Foot.Offset.Dual
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {c : Window d}

def Late (L : List (Box d)) (c : Window d) : Prop :=
  ∃ i, selected L (rank L) i c ∧ many L (rank L) i c = 2 ∧
    ∃ j, field L j c % 2 = 1 ∧ rank L i < rank L j

noncomputable def late (L : List (Box d)) (c : Window d) : Nat := by
  classical
  exact if Late L c then 1 else 0

private def nextOdd (L : List (Box d)) (i : Fin d) (c : Window d) :=
  field L i c % 2 = 1 ∧ ∃ a, selected L (rank L) a c ∧ many L (rank L) a c = 2 ∧
    rank L a < rank L i ∧ ∀ j, field L j c % 2 = 1 →
      rank L a < rank L j → rank L i ≤ rank L j

private theorem locate (h : Late L c) : ∃ i, nextOdd L i c := by
  obtain ⟨a,ha,one,j,hj,lt⟩ := h
  suffices ∀ n, (∃ t, field L t c % 2 = 1 ∧ rank L a < rank L t ∧ rank L t = n) →
      ∃ i, nextOdd L i c from this _ ⟨j,hj,lt,rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro ⟨i,hi,ai,rfl⟩
    by_cases e : ∃ t, field L t c % 2 = 1 ∧ rank L a < rank L t ∧ rank L t < rank L i
    · obtain ⟨t,ht,at',ti⟩ := e
      exact ih _ ti ⟨t,ht,at',rfl⟩
    exact ⟨i,hi,a,ha,one,ai,fun t ht at' => Nat.le_of_not_lt (fun ti => e ⟨t,ht,at',ti⟩)⟩

private theorem keep_next (h : nextOdd L i c) (u : Cut) : nextOdd L i (put c i u) := by
  obtain ⟨hi,a,ha,one,ai,near⟩ := h
  have low (t) (lt : rank L t < rank L i) :
      field L t (put c i u) % 2 = field L t c % 2 :=
    Classical.byContradiction fun e => Nat.not_le_of_lt lt (ordered i t ⟨c,u,hi,e⟩)
  refine ⟨by rw [field_self]; exact hi,a,⟨by rw [low a ai]; exact ha.1,?_⟩,?_,ai,?_⟩
  · intro t ht
    by_cases lt : rank L t < rank L i
    · rw [low t lt] at ht; exact ha.2 t ht
    omega
  · have e : (fun t => if rank L t = rank L a then field L t (put c i u) % 2 else 0) =
        (fun t => if rank L t = rank L a then field L t c % 2 else 0) := by
      funext t
      by_cases eq : rank L t = rank L a
      · simp only [eq,ite_true,low t (by omega)]
      · simp [eq]
    exact (congrArg sumI e).trans one
  · intro t ht alt
    by_cases lt : rank L t < rank L i
    · rw [low t lt] at ht; exact near t ht alt
    omega

private theorem same_next (hi : nextOdd L i c) :
    nextOdd L j c ↔ rank L j = rank L i ∧ field L j c % 2 = 1 := by
  obtain ⟨obi,a,ha,one,ai,near⟩ := hi
  constructor
  · rintro ⟨obj,b,hb,_,bj,near'⟩
    have e : rank L a = rank L b := Nat.le_antisymm (ha.2 b hb.1) (hb.2 a ha.1)
    exact ⟨Nat.le_antisymm (near' i obi (by omega)) (near j obj (by omega)),obj⟩
  · rintro ⟨eq,obj⟩
    exact ⟨obj,a,ha,one,by omega,fun t ht lt => by rw [eq]; exact near t ht lt⟩

private noncomputable def fee (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if nextOdd L i c then 60 / many L (rank L) i c else 0

private theorem fee_exact (w : Five L) (hi : nextOdd L i c) :
    1 ≤ many L (rank L) i c ∧ fee L i c * many L (rank L) i c = 60 := by
  classical
  let v (j : Fin d) := if rank L j = rank L i then field L j c % 2 else 0
  have lo : 1 ≤ sumI v := Nat.le_trans (by simp [v,hi.1]) (sumI_ge v i)
  have up : sumI v ≤ 5 := by
    apply Nat.le_trans _ (w i)
    apply sumI_mono
    intro j
    by_cases e : rank L j = rank L i
    · simp [v,e,component,same_component e.symm]; omega
    simp [v,e]
  rw [fee,ite_eq_left hi]
  change 1 ≤ sumI v ∧ 60 / sumI v * sumI v = 60
  exact ⟨lo,by
    rcases (by omega : sumI v = 1 ∨ sumI v = 2 ∨ sumI v = 3 ∨ sumI v = 4 ∨ sumI v = 5)
      with e|e|e|e|e <;> rw [e] <;> decide⟩

private theorem fees (w : Five L) (c : Window d) : sumI (fun i => fee L i c) = 60 * late L c := by
  classical
  by_cases h : Late L c
  · obtain ⟨i,hi⟩ := locate h
    have e : (fun j => fee L j c) =
        (fun j => fee L i c * (if rank L j = rank L i then field L j c % 2 else 0)) := by
      funext j
      by_cases hj : nextOdd L j c
      · obtain ⟨eq,odd⟩ := (same_next hi).mp hj
        have eq' : many L (rank L) j c = many L (rank L) i c := by
          change sumI (fun k => if rank L k = rank L j then field L k c % 2 else 0) =
            sumI (fun k => if rank L k = rank L i then field L k c % 2 else 0)
          rw [eq]
        simp [fee,hj,hi,eq',eq,odd]
      rw [fee,ite_eq_right hj]
      split
      · next eq =>
        have : field L j c % 2 ≠ 1 := fun odd => hj ((same_next hi).mpr ⟨eq,odd⟩)
        rw [show field L j c % 2 = 0 by omega,Nat.mul_zero]
      · rw [Nat.mul_zero]
    rw [e,sumI_mul,late,ite_eq_left h,Nat.mul_one]
    exact (fee_exact w hi).2
  have no (j) : ¬nextOdd L j c := by
    rintro ⟨hj,a,ha,one,aj,_⟩
    exact h ⟨a,ha,one,j,hj,aj⟩
  simp [fee,no,late,h,sumI_zero]

private theorem fee_line (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    9 * allAt i (fee L i) c ≤ 20 * allAt i (fun t => occupied L t * fee L i t) c := by
  classical
  by_cases hi : nextOdd L i c
  · have odd := odd_unique h i c hi.1
    let N (u) := 2 * occupied L (put c i u)
    have split : sum4 N + 2 * allAt i (emptyAt L) c = 8 := by
      have one (u : Cut) : N u + 2 * emptyAt L (put c i u) = 2 := by
        unfold N occupied emptyAt; split <;> decide
      have := one none; have := one (some 0); have := one (some 1); have := one (some 2)
      simp only [allAt,sum4,sum3] at *
      omega
    by_cases no : ∀ u, count L (put c i u) ≠ 0
    · simp only [allAt,sum4,sum3,occupied,no,ite_false,Nat.one_mul]; omega
    have six : sum4 N = 6 := by
      by_cases z : allAt i (emptyAt L) c = 0
      · exfalso
        apply no
        intro u he
        have e : emptyAt L (put c i u) = 1 := by simp [emptyAt,he]
        simp only [allAt,sum4,sum3] at z
        cases u with
        | none => omega
        | some a =>
          rcases (show a=0 ∨ a=1 ∨ a=2 by omega) with rfl|rfl|rfl <;> omega
      omega
    have cap (u) : 2*N u ≤ sum4 N ∧ N u % 2 = 0 := by
      rw [six]; unfold N occupied; split <;> decide
    have lim (u) (_ : N u = 0) :
        sum4 (fun v => many L (rank L) i (put c i v)) ≤
          4 * many L (rank L) i (put c i u) + 2 * (4 * many L (rank L) i (put c i u)) := by
      have a := competitor (L:=L) (r:=rank L) (put c i u) i
      have b := (fee_exact w (keep_next hi u)).1
      have p (j) : newPeer L (rank L) i (put c i u) j + (if j=i then 1 else 0) ≤
          component L i j := by
        by_cases e : j=i
        · subst j; simp [newPeer,field_self,hi.1,component,Path.nil]
        rw [ite_eq_right e,Nat.add_zero]
        unfold newPeer
        split
        · next hz => simp [component,same_component hz.1.symm]
        exact Nat.zero_le _
      have s := sumI_mono p
      rw [sumI_add,sumI_delta] at s
      have := w i
      simp only [allAt,sum4,sum3,put_twice] at a ⊢
      omega
    have k := zero_line N (fun u => fee L i (put c i u))
      (fun v => many L (rank L) i (put c i v)) 60 4
      (fun u => fee_exact w (keep_next hi u)) cap (by rw [six]) lim
    simp only [N,allAt,sum4,sum3,Nat.mul_assoc] at k ⊢
    omega
  have no (u : Cut) : ¬nextOdd L i (put c i u) := by
    intro hu
    apply hi
    simpa only [put_twice,put_back] using keep_next hu (axis c i)
  simp [allAt,sum4,sum3,fee,no]

theorem late_occupied (h : Double L) (w : Five L) :
    9 * census 1 1 (late L) ≤ 20 * census 1 1 (fun c => occupied L c * late L c) := by
  let P := fee L
  let Q (i : Fin d) (c : Window d) := occupied L c * P i c
  have row (i : Fin d) : 9 * census 1 1 (P i) ≤ 20 * census 1 1 (Q i) := by
    have hs := census_mono 1 1 (fee_line h w i)
    rw [census_mul,census_mul,average,average,Nat.mul_left_comm 9,Nat.mul_left_comm 20] at hs
    exact Nat.le_of_mul_le_mul_left hs (by decide)
  have s := sumI_mono row
  rw [sumI_mul,sumI_mul,← census_sumI 1 1 P,← census_sumI 1 1 Q] at s
  have e : (fun c => sumI (fun i => Q i c)) = (fun c => 60 * (occupied L c * late L c)) := by
    funext c
    unfold Q P
    rw [sumI_mul,fees w,Nat.mul_left_comm]
  rw [e] at s
  simp only [P,fees w,census_mul,Nat.mul_left_comm 9 60,Nat.mul_left_comm 20 60] at s
  exact Nat.le_of_mul_le_mul_left s (by decide)

theorem earlier {n : Nat} (p : ∃ i, selected L (rank L) i c ∧ many L (rank L) i c = n ∧
    ∃ j, field L j c % 2 = 1 ∧ rank L i < rank L j) :
    crowd L c ≤ n := by
  obtain ⟨i,h,t,_⟩ := p
  rw [←t]
  change sumI (vote L c) ≤ sumI (fun j => if rank L j = rank L i then field L j c % 2 else 0)
  apply sumI_mono; intro j
  by_cases u : serves L j c
  · have q := Nat.le_antisymm (u.1.2 i h.1) (h.2 j u.1.1)
    simp [vote,u,q,u.1.1]
  simp [vote,u]

theorem separate (L : List (Box d)) (c : Window d) :
    late L c + Refine.late L c ≤ 1 := by
  classical
  unfold late Refine.late
  split <;> split <;> try omega
  rename_i p q
  obtain ⟨i,a,t,_⟩ := p
  obtain ⟨j,b,u,_⟩ := q
  have eq := Nat.le_antisymm (a.2 j b.1) (b.2 i a.1)
  have e : many L (rank L) i c = many L (rank L) j c := by
    change sumI (fun k => if rank L k = rank L i then field L k c % 2 else 0) =
      sumI (fun k => if rank L k = rank L j then field L k c % 2 else 0)
    rw [eq]
  omega

end Ternary.Active.Refine.Foot.Offset.Dual
