import Ternary.Bridge
import Ternary.BridgeDeepPrice

/-! Direct the second transfer to intense lines with no later odd rank
at their zero. The resulting witness has several neighbors of that
same type, not just several productive neighbors. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {i : Fin d} {c : Window d}

def earlyLine (L : List (Box d)) (i : Fin d) (c : Window d) :=
  intense L i c ∧ ∃ u, count L (put c i u) = 0 ∧ ¬Late L (put c i u)

noncomputable def beam (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if earlyLine L i c then 1 else 0

noncomputable def beams (L : List (Box d)) (c : Window d) :=
  sumI (fun i => beam L i c)

/-- On top of the pure cluster, at least three transverse contacts
are early intense lines (at least four for seven productive contacts). -/
def deep (L : List (Box d)) (i : Fin d) (c : Window d) :=
  pure L i c ∧ cluster L c i ∧ 7 ≤ allAt i (beams L) c ∧
    19 ≤ allAt i (crowd L) c + allAt i (beams L) c

private noncomputable def stamp (L : List (Box d)) (i : Fin d) (c : Window d) : Nat := by
  classical
  exact if deep L i c then 1 else 0

noncomputable def deepCount (L : List (Box d)) :=
  census 1 1 (fun c => sumI (fun i => stamp L i c))

theorem beam_same (L : List (Box d)) (i : Fin d) (c : Window d) (u : Cut) :
    beam L i (put c i u) = beam L i c := by
  classical
  have he : intense L i (put c i u) ↔ intense L i c := by
    have eq := (same L i c u).1
    unfold extra at eq
    split at eq <;> split at eq <;> grind
  have eq : earlyLine L i (put c i u) ↔ earlyLine L i c := by
    simp [earlyLine,he,put_twice]
  simp [beam,eq]

theorem early_star (h : Double L) (line : earlyLine L i c) :
    count L (put c i none) = 0 ∧
    ∀ j, field L j (put c i none) % 2 = 1 → j=i := by
  classical
  obtain ⟨hi,u,z,no⟩ := line
  let x := put c i u
  have ex : intense L i x := by
    have a : extra L i x = 1 := (same L i c u).1.trans (ite_eq_left hi)
    unfold extra at a; split at a <;> grind
  have sel := ex.1.1
  have one : crowd L x = 1 := unique_one h z ex
  have alone (j) (hj : serves L j x) : j=i := by
    by_cases eq : j=i
    · exact eq
    have row (t) : (if t=i then 1 else 0) + (if t=j then 1 else 0) ≤ vote L x t := by
      by_cases ti : t=i
      · subst t; simp [vote,ex.1,Ne.symm eq]
      by_cases tj : t=j
      · subst t; simp [vote,hj,eq]
      simp [ti,tj]
    have a := sumI_mono row
    rw [sumI_add,sumI_delta,sumI_delta] at a
    change 1+1 ≤ crowd L x at a
    omega
  have owned (j) (hj : field L j x % 2 = 1) (e : rank L i = rank L j) : j=i := by
    exact alone j ⟨⟨hj,fun t ht => by rw [←e]; exact sel.2 t ht⟩,
      axis x j,by rw [put_back]; exact z⟩
  have only_rank : many L (rank L) i x = 1 := by
    change sumI (fun j => if rank L j = rank L i then field L j x % 2 else 0) = 1
    have he : (fun j => if rank L j = rank L i then field L j x % 2 else 0) =
        (fun j => if j=i then 1 else 0) := by
      funext j
      by_cases e : j=i
      · subst j; simp [sel.1]
      by_cases eq : rank L j = rank L i
      · have notOdd : field L j x % 2 ≠ 1 := fun hj => e (owned j hj eq.symm)
        simp [eq,e]; omega
      simp [eq,e]
    rw [he,sumI_delta]
  have only_axis (j) (hj : field L j x % 2 = 1) : j=i := by
    rcases Nat.eq_or_lt_of_le (sel.2 j hj) with eq|lt
    · exact owned j hj eq
    · exact (no ⟨i,sel,only_rank,j,hj,lt⟩).elim
  have star : axis x i = none := by
    apply Classical.byContradiction
    intro hn
    have ht (j) : term L x j % 2 = (0:Nat)%2 := by
      by_cases e : j=i
      · subst j; simp [term,hn]
      have : field L j x % 2 ≠ 1 := fun odd => e (only_axis j odd)
      unfold term; split <;> omega
    have zero : carry L x = 0 := by
      have := mod_sum (g:=fun _ => 0) ht
      rw [sumI_zero] at this
      exact this
    have hc : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    rw [show count L x = 0 from z,zero] at hc
    contradiction
  change axis (put c i u) i = none at star
  rw [axis_put_self] at star
  exact star ▸ (show count L (put c i u) = 0 ∧
    ∀ j, field L j (put c i u) % 2 = 1 → j=i from ⟨z,only_axis⟩)

theorem early_letter (h : Double L) (line : earlyLine L i c) (pos : count L c ≠ 0) :
    axis c i ≠ none := by
  intro eq
  have z := (early_star h line).1
  rw [←eq,put_back] at z
  exact pos z

private theorem beam_le (L : List (Box d)) (i : Fin d) (c : Window d) :
    beam L i c ≤ extra L i c := by
  by_cases e : earlyLine L i c
  · simp [beam,e,extra,e.1]
  simp [beam,e]

private theorem band (w : Five L) (c : Window d) :
    beams L c ≤ hot L c ∧ hot L c ≤ crowd L c ∧ crowd L c ≤ 5 := by
  refine ⟨sumI_mono (fun i => beam_le L i c),sumI_mono (fun i => part L i c),?_⟩
  by_cases e : ∃ i, serves L i c
  · obtain ⟨i,hi⟩ := e
    exact (crowd_size w hi).2
  have zero (i) : vote L c i = 0 := ite_eq_right (fun hi => e ⟨i,hi⟩)
  rw [crowd,show vote L c = fun _ => 0 by funext i; exact zero i,sumI_zero]
  decide


private theorem at_star (h : Double L) (line : earlyLine L i c) (z : count L c = 0) :
    axis c i = none ∧ ∀ j, field L j c % 2 = 1 → j=i := by
  have a := early_star h line
  have p := odd_unique h i c line.1.1.1.1
  have r : axis c i = none := by
    have hz : emptyAt L (put c i (axis c i)) = 1 := by rw [put_back,emptyAt,ite_eq_left z]
    have hs : emptyAt L (put c i none) = 1 := ite_eq_left a.1
    cases e : axis c i with
    | none => rfl
    | some t =>
      rw [e] at hz
      simp only [allAt,sum4,sum3] at p
      rcases (show t=0 ∨ t=1 ∨ t=2 by omega) with u|u|u <;> subst t <;> omega
  rw [←r,put_back] at a
  exact ⟨r,a.2⟩

private noncomputable def available (L : List (Box d)) (c : Window d) :=
  if count L c = 0 then 0 else crowd L c-1

private noncomputable def getAward (L : List (Box d)) (c : Window d) :=
  if count L c = 0 then 0 else award (crowd L c) (hot L c) (beams L c)

private noncomputable def debitAt (L : List (Box d)) (i : Fin d) (c : Window d) :=
  6*pay L i c + 144*(single L c*vote L c i) + 10*available L c*vote L c i

private noncomputable def gain (L : List (Box d)) (i : Fin d) (c : Window d) :=
  6*(count L c*pay L i c) + (3*available L c*extra L i c +
    (7*available L c + getAward L c)*beam L i c)

private noncomputable def charge (L : List (Box d)) (i : Fin d) (c : Window d) :=
  (emptyAt L c*late L c)*extra L i c

private theorem deep_line (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (debitAt L i) c ≤ allAt i (gain L i) c +
    116*allAt i (charge L i) c + 60*allAt i (stamp L i) c := by
  classical
  by_cases hi : serves L i c
  · obtain ⟨a,za⟩ := hi.2
    have odd := line_carry L c i
    rw [hi.1.1] at odd
    have hc (u : Cut) : count L (put c i u) % 4 + 2*carry L (put c i u) = 2 :=
      carry_formula h _
    have hm : allAt i (count L) c % 4 = 2 := by
      have := hc none
      have := hc (some 0)
      have := hc (some 1)
      have := hc (some 2)
      simp only [allAt,sum4,sum3] at *
      omega
    have q := joint_count (keep hi a)
    have p := pressure _ (keep hi a) za
    have t := w i
    have ep (f : Window d → Nat) : allAt i f (put c i a) = allAt i f c := by
      simp only [allAt,sum4,sum3,put_twice]
    rw [ep] at p
    have cap : allAt i (crowd L) c ≤ 10+2*crowd L (put c i a) := by omega
    have s := deep_numeric (fun u => count L (put c i u)) (fun u => pay L i (put c i u))
      (fun u => crowd L (put c i u)) (fun u => single L (put c i u))
      (fun u => hot L (put c i u)) (fun u => beams L (put c i u))
      (fun u => stamp L i (put c i u)) (fun u => charge L i (put c i u))
      a (extra L i c) (beam L i c) (fun u => weight w (keep hi u)) (fun _ => rfl)
      (on_line h i c) hm za cap
    have st : (extra L i c = 0 ∧ beam L i c = 0 ∧
        (crowd L (put c i a) = 1 → allAt i (crowd L) c ≤ 8)) ∨
        (extra L i c = 1 ∧ crowd L (put c i a) = 1 ∧ hot L (put c i a) = 1 ∧
        (∀ u, beams L (put c i u) ≤ hot L (put c i u)) ∧
        (∀ u, hot L (put c i u) ≤ crowd L (put c i u)) ∧
        ((beam L i c = 1 ∧ beams L (put c i a) = 1) ∨
          (beam L i c = 0 ∧ charge L i (put c i a) = 1))) := by
      by_cases ex : intense L i c
      · have he : extra L i c = 1 := ite_eq_left ex
        have ha := (same L i c a).1.trans he
        have hx : intense L i (put c i a) := by unfold extra at ha; split at ha <;> grind
        have one := unique_one h za hx
        have hl := (band w (put c i a)).2.1
        have ub : extra L i (put c i a) ≤ hot L (put c i a) := sumI_ge (fun j => extra L j (put c i a)) i
        refine .inr ⟨he,one,by omega,fun _ => (band w _).1,fun _ => (band w _).2.1,?_⟩
        by_cases be : earlyLine L i c
        · have bo : beam L i c = 1 := ite_eq_left be
          have bn : beam L i (put c i a) ≤ beams L (put c i a) := sumI_ge (fun j => beam L j (put c i a)) i
          have := beam_same L i c a
          have := (band w (put c i a)).1
          exact .inl ⟨bo,by omega⟩
        have lateZ : Late L (put c i a) :=
          Classical.byContradiction fun early => be ⟨ex,a,za,early⟩
        exact .inr ⟨ite_eq_right be,by simp [charge,emptyAt,za,late,lateZ,ha]⟩
      exact .inl ⟨ite_eq_right ex,ite_eq_right (fun e => ex e.1),fun one =>
        Nat.le_of_not_lt fun bad => ex ⟨hi,bad,a,za,one⟩⟩
    have f : beam L i c = 1 → crowd L (put c i a) = 1 →
        triangle (fun u => count L (put c i u)) (fun u => crowd L (put c i u)) →
        11 ≤ allAt i (crowd L) c → allAt i (crowd L) c ≤ 12 →
        allAt i (hot L) c ≤ allAt i (crowd L) c →
        31 ≤ 2*allAt i (crowd L) c + allAt i (hot L) c →
        7 ≤ allAt i (hot L) c → 7 ≤ allAt i (beams L) c →
        19 ≤ allAt i (crowd L) c + allAt i (beams L) c → stamp L i (put c i a) = 1 := by
      intro be one tri lo up he cost cut clean many
      have b := (beam_same L i c a).trans be
      have er : earlyLine L i (put c i a) := by unfold beam at b; split at b <;> grind
      apply ite_eq_left
      refine ⟨⟨⟨keep hi a,za,one,by omega,?_⟩,at_star h er za⟩,
        ⟨za,one,er.1,by omega,allAt i (crowd L) c-4,allAt i (hot L) c-4,?_⟩,
        by rw [ep]; exact clean,by rw [ep,ep]; exact many⟩
      · simpa only [put_twice] using tri
      · rw [ep,ep]; omega
    have r := s st f
    have vote1 (u) : vote L (put c i u) i = 1 := ite_eq_left (keep hi u)
    have fee (u) := (same L i c u).1
    simpa only [allAt,sum4,sum3,debitAt,gain,vote1,fee,beam_same,Nat.mul_one,available,
      getAward,rem,ads] using r
  have no (u : Cut) : ¬serves L i (put c i u) := by
    intro e
    apply hi
    simpa only [put_twice,put_back] using keep e (axis c i)
  simp [allAt,sum4,sum3,debitAt,pay,vote,no]


private theorem ledger (h : Double L) (w : Five L) (c : Window d) :
    360 + 144*single L c + sumI (fun i => gain L i c) ≤
      sumI (fun i => debitAt L i c) + 360*count L c := by
  have pool := pooled w c
  have a : 6*reserve L c+144*single L c ≤
      6*(count L c*reserve L c) + 144*(single L c*crowd L c) := by
    classical
    by_cases e : ∃ i, serves L i c
    · have z : reserve L c = 0 := ite_eq_left e
      obtain ⟨i,hi⟩ := e
      have := Nat.le_mul_of_pos_right (single L c) (crowd_size w hi).1
      rw [z,Nat.mul_zero]; omega
    have rs : reserve L c = 60 := ite_eq_right e
    have nz := bonus_reserve h c
    rw [rs] at nz ⊢
    have hn : count L c % 4+2*carry L c=2 := carry_formula h c
    unfold single at nz ⊢
    split <;> omega
  have b : 3*available L c*hot L c + (7*available L c + getAward L c)*beams L c ≤
      10*available L c*crowd L c := by
    obtain ⟨x,y,z⟩ := band w c
    by_cases q : count L c=0
    · simp [available,getAward,q]
    simpa [available,getAward,q] using funded z y x
  have m := congrArg (fun n => count L c * n) pool
  simp only [Nat.mul_add] at m
  unfold gain debitAt
  rw [sumI_add,sumI_mul,sumI_mul,sumI_add,sumI_mul,sumI_mul,
      sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_mul]
  simp only [beams,hot,crowd] at a b
  omega

private theorem charge_bound (h : Double L) (w : Five L) (c : Window d) :
    sumI (fun i => charge L i c) + occupied L c*late L c ≤ late L c := by
  unfold charge
  rw [sumI_mul]
  by_cases z : count L c = 0
  · have b : hot L c ≤ 1 := by
      by_cases e : ∃ i, intense L i c
      · obtain ⟨i,hi⟩ := e
        exact Nat.le_trans (band w c).2.1 (Nat.le_of_eq (unique_one h z hi))
      have zero (i) : extra L i c = 0 := ite_eq_right (fun hi => e ⟨i,hi⟩)
      simp [hot,zero,sumI_zero]
    simpa [occupied,emptyAt,z,hot] using Nat.mul_le_mul_left (late L c) b
  simp [occupied,emptyAt,z]

theorem deep_bound (h : Double L) (w : Five L) :
    162*4^d + census 1 1 (single L) ≤ 162*(2^d * L.length) + 27*deepCount L := by
  have e (i : Fin d) : census 1 1 (debitAt L i) ≤ census 1 1 (gain L i) +
      116*census 1 1 (charge L i) + 60*census 1 1 (stamp L i) := by
    have s := census_mono 1 1 (deep_line h w i)
    rw [census_add,census_add,census_mul,census_mul,average,average,average,average] at s
    omega
  have s := sumI_mono e
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul] at s
  have a := census_mono 1 1 (ledger h w)
  rw [census_add,census_add,census_add,census_const,census_mul,census_mul,census_count,
    census_sumI 1 1 (gain L),census_sumI 1 1 (debitAt L),show (1+3*1:Nat)=4 by decide] at a
  have b := census_mono 1 1 (charge_bound h w)
  rw [census_add,census_sumI 1 1 (charge L)] at b
  have l := late_occupied h w
  have g := census_mono 1 1 (late_single L)
  rw [deepCount,census_sumI 1 1 (stamp L)]
  omega

theorem exists_deep (h : Double L) (w : Five L) (small : L.length < 2^d) :
    ∃ c i, deep L i c := by
  classical
  apply Classical.byContradiction
  intro no
  have zero (c : Window d) (i : Fin d) : stamp L i c = 0 :=
    ite_eq_right (fun h => no ⟨c,i,h⟩)
  have z : deepCount L = 0 := by
    simp [deepCount,zero,sumI_zero,census_const]
  have hs := deep_bound h w
  have ht := Nat.mul_lt_mul_of_pos_left small (Nat.pow_pos (show 0<2 by decide) (n:=d))
  rw [← Nat.mul_pow] at ht
  change 2^d * L.length < 4^d at ht
  omega

end Ternary.Active.Refine
