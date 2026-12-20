import Ternary.IslandSizeSplit

/-! A local deficit needs five distinct participating directions, without
any assumption on the ambient graph. The equality split then gives 91. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

noncomputable def participants (L : List (Box d)) (K : Window d → Nat) :=
  sumI (SmallGrid.live (productiveMarks L K))

private theorem witness (cl : ClosedOn L K) {c : Window d} {i : Fin d}
    (hk : K c ≠ 0) (s : serves L i c) :
    SmallGrid.live (productiveMarks L K) i = 1 := by
  obtain ⟨u,hu⟩ := s.2
  have p := point_lower (productiveMarks L K i) (put c i u)
  simp only [productiveMarks,cl c i s u,emptyAt,ite_eq_left hu,vote,
    ite_eq_left (keep s u),Nat.mul_one] at p
  unfold SmallGrid.live
  apply ite_eq_right
  intro z
  omega

private theorem budget (cl : ClosedOn L K) (c : Window d) (hk : K c ≠ 0) :
    crowd L c ≤ participants L K := by
  apply sumI_mono
  intro i
  by_cases s : serves L i c
  · simp [vote,s,witness cl hk s]
  simp [vote,s]

private theorem returning_budget (cl : ClosedOn L K) {c : Window d} {i : Fin d}
    (hk : K c ≠ 0) (s : serves L i c) :
    crowd L c + sumI (rival L i c) ≤ participants L K := by
  have row (j) : vote L c j + rival L i c j ≤ SmallGrid.live (productiveMarks L K) j := by
    by_cases hj : serves L j c
    · have ne : field L j c % 2 ≠ 0 := by rw [hj.1.1]; decide
      simp [vote,hj,rival,ne,witness cl hk hj]
    rw [show vote L c j = 0 from ite_eq_right hj,Nat.zero_add]
    unfold rival
    split
    · next h =>
      obtain ⟨_,_,u,hu⟩ := h
      rw [witness cl (by rw [cl c i s u]; exact hk) hu]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  have e := sumI_mono row
  rw [sumI_add] at e
  exact e

private noncomputable def fee (L : List (Box d)) (K : Window d → Nat) (i : Fin d)
    (c : Window d) := K c * emptyAt L c * ((10-crowd L c)*vote L c i)

private noncomputable def furnish (L : List (Box d)) (K : Window d → Nat) (i : Fin d)
    (c : Window d) := K c * occupied L c * ((6-crowd L c)*vote L c i)

private theorem transaction (h : Double L) (cl : ClosedOn L K)
    (few : participants L K ≤ 4) (i : Fin d) (c : Window d) :
    allAt i (fee L K i) c ≤ allAt i (furnish L K i) c := by
  classical
  by_cases hi : serves L i c
  · by_cases active : K c ≠ 0
    · obtain ⟨a,ha⟩ := hi.2
      let V (u) := put c i u
      obtain ⟨b,e,f,_,_,he⟩ := arrange (fun _ => 0) a
      have every (g : Window d → Nat) : g (V a) + (g (V b)+g (V e)+g (V f)) =
          allAt i g c := he (fun u => g (V u))
      have hx := odd_unique h i c hi.1.1
      rw [←every] at hx
      change count L (V a) = 0 at ha
      have hn : count L (V b) ≠ 0 ∧ count L (V e) ≠ 0 ∧ count L (V f) ≠ 0 := by
        simp only [emptyAt,ha,ite_true] at hx
        refine ⟨fun hh => ?_,fun hh => ?_,fun hh => ?_⟩ <;>
          simp only [hh,ite_true] at hx <;> omega
      have ret := returning_budget cl (by rw [cl c i hi a]; exact active) (keep hi a)
      have u := pressure (V a) (keep hi a) ha
      have eq : allAt i (crowd L) (V a) = allAt i (crowd L) c := by
        simp only [allAt,sum4,sum3,V,put_twice]
      rw [eq,←every] at u
      change crowd L (V a) + sumI (rival L i (V a)) ≤ participants L K at ret
      have votes (t) : vote L (V t) i = 1 := ite_eq_left (keep hi t)
      have stay (t) : K (V t) = K c := cl c i hi t
      rw [←every,←every]
      simp only [fee,furnish,votes,stay,emptyAt,occupied,ha,hn.1,hn.2.1,hn.2.2,ite_true,
        ite_false,Nat.mul_one,Nat.mul_zero,Nat.zero_mul,Nat.add_zero,Nat.zero_add]
      rw [←Nat.mul_add,←Nat.mul_add]
      apply Nat.mul_le_mul_left
      omega
    have zero : K c = 0 := Classical.byContradiction active
    simp [allAt,sum4,sum3,fee,cl c i hi,zero]
  have no (u : Cut) : ¬serves L i (put c i u) := by
    intro s
    apply hi
    simpa only [put_twice,put_back] using keep s (axis c i)
  simp [allAt,sum4,sum3,fee,vote,no]


theorem five_participants (h : Double L) (cl : ClosedOn L K)
    (deficit : subtotal K (count L) < census 1 1 K) :
    5 ≤ participants L K := by
  apply Nat.le_of_not_lt
  intro less
  have few : participants L K ≤ 4 := by omega
  have row (i) : census 1 1 (fee L K i) ≤ census 1 1 (furnish L K i) := by
    have e := census_mono 1 1 (transaction h cl few i)
    rw [average,average] at e
    omega
  have low (x : Window d) : 9*(K x*emptyAt L x) ≤ sumI (fun i => fee L K i x) := by
    unfold fee
    rw [sumI_mul,sumI_mul,Nat.mul_comm 9]
    by_cases e : K x = 0
    · simp [e]
    by_cases z : count L x = 0
    · obtain ⟨i,hi⟩ := live_at h z
      have upper := budget cl x e
      have lo : 1 ≤ crowd L x := Nat.le_trans (by simp [vote,hi]) (sumI_ge (vote L x) i)
      apply Nat.mul_le_mul_left
      change 9 ≤ (10-crowd L x)*crowd L x
      rcases (show crowd L x=1 ∨ crowd L x=2 ∨ crowd L x=3 ∨ crowd L x=4 by omega)
        with a|a|a|a <;> rw [a] <;> decide
    simp [emptyAt,z]
  have high (x : Window d) : sumI (fun i => furnish L K i x) ≤ 9*(K x*occupied L x) := by
    unfold furnish
    rw [sumI_mul,sumI_mul,Nat.mul_comm 9]
    by_cases e : K x = 0
    · simp [e]
    have upper := budget cl x e
    apply Nat.mul_le_mul_left
    change (6-crowd L x)*crowd L x ≤ 9
    rcases (show crowd L x=0 ∨ crowd L x=1 ∨ crowd L x=2 ∨ crowd L x=3 ∨ crowd L x=4 by
      omega) with a|a|a|a|a <;> rw [a] <;> decide
  have s := sumI_mono row
  rw [←census_sumI 1 1 (fee L K),←census_sumI 1 1 (furnish L K)] at s
  have b := Nat.le_trans (census_mono 1 1 low) (Nat.le_trans s (census_mono 1 1 high))
  rw [census_mul,census_mul] at b
  change 9*subtotal K (emptyAt L) ≤ 9*subtotal K (occupied L) at b
  have := local_mass h K
  omega

theorem island_size (h : Double L) (binary : ∀ c, K c ≤ 1) (cl : ClosedOn L K)
    (deficit : subtotal K (count L) < census 1 1 K) :
    45 ≤ subtotal K (occupied L) ∧ 46 ≤ subtotal K (emptyAt L) ∧
      91 ≤ census 1 1 K := by
  have min := island_minimum h binary cl deficit
  have m := local_mass h K
  have b := marked_holes h K
  by_cases e : subtotal K (occupied L) = 44
  · have hi : 45 ≤ productiveCount L K := by omega
    have bound (c : Window d) : K c * occupied L c ≤ 1 := by
      have := binary c
      unfold occupied; split <;> omega
    exact (SmallGrid.five_not_tight (marks_supported h binary cl) bound e hi
      (five_participants h cl deficit)).elim
  omega

theorem island_range (h : Double L) (small : L.length < 2^d) :
    ∃ K a i, Island L K a i ∧ subtotal K (count L) < census 1 1 K ∧
      5 ≤ participants L K ∧ 45 ≤ subtotal K (occupied L) ∧
      46 ≤ subtotal K (emptyAt L) ∧ 91 ≤ census 1 1 K := by
  obtain ⟨K,a,i,S,e⟩ := isolate h small
  exact ⟨K,a,i,S,e,five_participants h S.closed e,island_size h S.binary S.closed e⟩

end Ternary.Active.Refine
