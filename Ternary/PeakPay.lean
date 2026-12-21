import Ternary.GrowFinal

/-! Sharpen the second-rank fee by using the integer reciprocal sum on
the three occupied positions. The private definitions below are the
same as in ActiveSuffix; we charge a new pointwise bound to this route. -/
namespace Ternary.Active.Refine.Foot.Offset.Peak
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {c : Window d}

private def nextOdd (L : List (Box d)) (i : Fin d) (c : Window d) :=
  field L i c % 2 = 1 ∧ ∃ a, selected L (rank L) a c ∧ many L (rank L) a c = 1 ∧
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


private theorem reciprocal : ∀ a b c : Fin 5,
    let x := a.val+1
    let y := b.val+1
    let z := c.val+1
    x+y+z ≤ 11 → 50 ≤ 60/x + 60/y + 60/z := by decide

private theorem line (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    5 * allAt i (fee L i) c ≤ 11 * allAt i (fun t => occupied L t * fee L i t) c := by
  classical
  by_cases hi : nextOdd L i c
  · have odd := odd_unique h i c hi.1
    by_cases no : ∀ u, count L (put c i u) ≠ 0
    · simp only [allAt,sum4,sum3,occupied,no,ite_false,Nat.one_mul]; omega
    obtain ⟨u,g⟩ : ∃ u, count L (put c i u) = 0 :=
      Classical.byContradiction (fun t => no fun u z => t ⟨u,z⟩)
    let n (u) := many L (rank L) i (put c i u)
    have ran (v) : 1 ≤ n v ∧ n v ≤ 5 := by
      constructor
      · exact (fee_exact w (keep_next hi v)).1
      change sumI (fun j => if rank L j = rank L i then field L j (put c i v) % 2 else 0) ≤ 5
      apply Nat.le_trans _ (w i); apply sumI_mono; intro j
      by_cases e : rank L j = rank L i
      · simp [e,component,same_component e.symm]; omega
      simp [e]
    have eq (v) : fee L i (put c i v) = 60/n v := ite_eq_left (keep_next hi v)
    have lim : sum4 n ≤ 4 * n u + 8 := by
      have a := competitor (L:=L) (r:=rank L) (put c i u) i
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
      simp only [n,allAt,sum4,sum3,put_twice] at a ⊢
      omega

    obtain ⟨a,b,e,_,_,p⟩ := arrange n u
    rw [←p] at lim
    rw [allAt,←p] at odd
    have pos (v) (z : emptyAt L (put c i v) = 0) : occupied L (put c i v) = 1 := by
      by_cases hz : count L (put c i v)=0 <;> simp [emptyAt,occupied,hz] at z ⊢
    rw [show emptyAt L (put c i u) = 1 from ite_eq_left g] at odd
    have low : 50 ≤ 60/n a + 60/n b + 60/n e ∨ 2 ≤ n u := by
      have := ran a; have := ran b; have := ran e
      have y := reciprocal ⟨n a-1,by omega⟩ ⟨n b-1,by omega⟩ ⟨n e-1,by omega⟩
      simp only [Nat.sub_add_cancel (ran a).1,Nat.sub_add_cancel (ran b).1,Nat.sub_add_cancel (ran e).1] at y
      omega
    have floor (v) : 12 ≤ 60/n v := by
      have := ran v
      rcases (show n v=1 ∨ n v=2 ∨ n v=3 ∨ n v=4 ∨ n v=5 by omega)
        with f|f|f|f|f <;> rw [f] <;> decide
    rw [allAt,allAt,←p,←p,show occupied L (put c i u)=0 from ite_eq_left g,
      pos a (by omega),pos b (by omega),pos e (by omega)]
    simp only [eq,Nat.zero_mul,Nat.one_mul]
    have := floor a; have := floor b; have := floor e
    have := ran u
    rcases (show n u=1 ∨ n u=2 ∨ n u=3 ∨ n u=4 ∨ n u=5 by omega)
      with f|f|f|f|f <;> rw [f] <;> omega
  have no (u : Cut) : ¬nextOdd L i (put c i u) := by
    intro hu
    apply hi
    simpa only [put_twice,put_back] using keep_next hu (axis c i)
  simp [allAt,sum4,sum3,fee,no]

theorem late_price (h : Double L) (w : Five L) :
    5 * census 1 1 (late L) ≤ 11 * census 1 1 (fun c => occupied L c * late L c) := by
  let P := fee L
  let Q (i : Fin d) (c : Window d) := occupied L c * P i c
  have row (i : Fin d) : 5 * census 1 1 (P i) ≤ 11 * census 1 1 (Q i) := by
    have hs := census_mono 1 1 (line h w i)
    rw [census_mul,census_mul,average,average,Nat.mul_left_comm 5,Nat.mul_left_comm 11] at hs
    exact Nat.le_of_mul_le_mul_left hs (by decide)
  have s := sumI_mono row
  rw [sumI_mul,sumI_mul,← census_sumI 1 1 P,← census_sumI 1 1 Q] at s
  have e : (fun c => sumI (fun i => Q i c)) = (fun c => 60 * (occupied L c * late L c)) := by
    funext c
    unfold Q P
    rw [sumI_mul,fees w,Nat.mul_left_comm]
  rw [e] at s
  simp only [P,fees w,census_mul,Nat.mul_left_comm 5 60,Nat.mul_left_comm 11 60] at s
  exact Nat.le_of_mul_le_mul_left s (by decide)

end Ternary.Active.Refine.Foot.Offset.Peak
