import Ternary.OffsetTripleShape

/-! Across all islands, reserve 24/60 of each lightly used positive
position, and a full unit when no line is productive. Bill a pure
strained line its own shortfall instead of the uniform maximum. -/
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart
variable {d : Nat} {L : List (Box d)} {x : Window d} {i : Fin d}

noncomputable def bill (L : List (Box d)) (i : Fin d) (x : Window d) := by
  classical
  exact if pure L i x then actual L i x else 10*flag L i x

noncomputable def pureBill (L : List (Box d)) (i : Fin d) (x : Window d) := by
  classical
  exact if pure L i x then actual L i x else 0

noncomputable def idle (L : List (Box d)) (c : Window d) : Nat := by
  classical
  exact if ∃ i, serves L i c then 0 else 1

private theorem bonus (N W S : Cut → Nat)
    (hn : ∀ u, 2*N u ≤ sum4 N ∧ N u % 2 = 0)
    (hm : sum4 N % 4 = 2)
    (hw : ∀ u, 12 ≤ W u ∧ W u ≤ 60)
    (hs : ∀ u, S u = 0 ∨ (S u = 1 ∧ W u = 60 ∧ 0 < N u))
    (ha : ∃ a, N a = 0) (hx : ∃ u, S u ≠ 0) :
    sum4 (fun u => (5+2*S u)*W u) ≤ 5*sum4 (fun u => N u*W u) := by
  obtain ⟨a,za⟩ := ha
  obtain ⟨b,c,v,_,_,e⟩ := arrange W a
  have en := e N
  rw [za] at en
  have hb := hn b
  have hc := hn c
  have hv := hn v
  have nb : 2 ≤ N b := by omega
  have nc : 2 ≤ N c := by omega
  have nv : 2 ≤ N v := by omega
  have receipt (u) (h : 2 ≤ N u) :
      (5+2*S u)*W u + 60 + 120*S u ≤ 5*(N u*W u) := by
    have := Nat.mul_le_mul_right (W u) h
    have := hw u
    rcases hs u with he|⟨he,e,_⟩ <;> rw [he] <;> omega
  have db := receipt b nb
  have dc := receipt c nc
  have dv := receipt v nv
  have sa : S a=0 := by have := hs a; omega
  have wa := hw a
  have mf := e S
  obtain ⟨x,sx⟩ := hx
  have mx : 0 < sum4 S := by
    obtain ⟨u,y,z,_,_,eq⟩ := arrange S x
    have := eq S; omega
  rw [←e,←e,sa]
  omega

private theorem pure_charge (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (pay L i) c ≤ allAt i (fun t => count L t * pay L i t) c +
      allAt i (bill L i) c := by
  classical
  have q := line_cost h w i c
  by_cases p : pure L i (put c i none)
  · have hz := p.1.2.1
    have hp (v : Fin 3) : count L (put c i (some v)) = 2 := by
      simpa only [put_twice] using Corner.pos_of_pure p v
    have fz (v : Fin 3) : flag L i (put c i (some v)) = 0 := by
      apply ite_eq_right
      intro s
      have := s.2.1; rw [hp] at this; contradiction
    have fi : flag L i (put c i none) = 1 := ite_eq_left p.1
    have e : pay L i (put c i none) = 60 := by
      rw [(Refine.weight w p.1.1).1,p.1.2.2.1]
    have b : bill L i (put c i none) = actual L i (put c i none) := ite_eq_left p
    simp only [allAt,sum4,sum3,hp,hz,e,fz,fi,b,actual,put_twice,Nat.zero_mul] at q ⊢
    omega
  have diff (u) : bill L i (put c i u) = 10*flag L i (put c i u) := by
    apply ite_eq_right
    intro y
    have eq : u=none := (axis_put_self c i u).symm.trans y.2.1
    subst u; exact p y
  simp only [allAt,sum4,sum3,diff,Nat.mul_add] at q ⊢
  exact q

theorem billed_line (h : Double L) (w : Five L) (i : Fin d) (c : Window d) :
    allAt i (fun t => (5+2*single L t) * pay L i t) c ≤
      5*allAt i (fun t => count L t * pay L i t) c + 5*allAt i (bill L i) c := by
  classical
  by_cases hi : serves L i c
  · by_cases hx : ∃ u, single L (put c i u) ≠ 0
    · have hm := Corner.line_mod h c i
      rw [hi.1.1] at hm
      apply Nat.le_trans _ (Nat.le_add_right _ _)
      refine bonus (fun u => count L (put c i u)) (fun u => pay L i (put c i u))
        (fun u => single L (put c i u)) (on_line h i c) hm ?_ ?_ hi.2 hx
      · intro u
        have := min_pay (Refine.weight w (keep hi u))
        exact ⟨this.1,this.2.1⟩
      intro u
      have t := Refine.weight w (keep hi u)
      unfold single
      split
      · next e =>
        have eq : crowd L (put c i u) = 1 := by omega
        exact .inr ⟨rfl,by rw [t.1,eq],e.1⟩
      · exact .inl rfl
    have zero (u) : single L (put c i u) = 0 := Classical.byContradiction (fun h => hx ⟨u,h⟩)
    have hs := pure_charge h w i c
    simp only [allAt,sum4,sum3,zero,Nat.mul_zero,Nat.add_zero] at hs ⊢
    omega
  have zero (u : Cut) : ¬serves L i (put c i u) := by
    intro hu; apply hi
    simpa only [put_twice,put_back] using keep hu (axis c i)
  simp [allAt,sum4,sum3,pay,vote,zero]

theorem idle_charge (h : Double L) (c : Window d) :
    (5+2*single L c)*reserve L c + 180*idle L c ≤ 5*(count L c * reserve L c) := by
  classical
  by_cases e : ∃ i, serves L i c
  · simp [reserve,idle,e]
  have z : count L c ≠ 0 := fun q => e (live_at h q)
  have u : count L c % 4 + 2*carry L c = 2 := carry_formula h c
  have s : single L c ≤ 1 := by unfold single; split <;> omega
  simp only [idle,reserve,ite_eq_right e]; omega

noncomputable def cost (L : List (Box d)) :=
  census 1 1 (fun c => sumI (fun i => bill L i c))
noncomputable def pureCost (L : List (Box d)) :=
  census 1 1 (fun c => sumI (fun i => pureBill L i c))

theorem reserve_bill (h : Double L) (w : Five L) :
    60*4^d + 24*census 1 1 (single L) + 36*census 1 1 (idle L) ≤
      60*(2^d * L.length) + cost L := by
  let P (i : Fin d) (c : Window d) := (5+2*single L c) * pay L i c
  let Q (i : Fin d) (c : Window d) := count L c * pay L i c
  have row (i : Fin d) : census 1 1 (P i) ≤
      5*census 1 1 (Q i) + 5*census 1 1 (bill L i) := by
    have hs := census_mono 1 1 (billed_line h w i)
    rw [census_add,census_mul,census_mul,average,average,average] at hs
    unfold Q P; omega
  have whole := sumI_mono row
  rw [sumI_add,sumI_mul,sumI_mul,← census_sumI 1 1 P,← census_sumI 1 1 Q,
    ← census_sumI 1 1 (bill L)] at whole
  have hr := census_mono 1 1 (idle_charge h)
  rw [census_add,census_mul,census_mul] at hr
  have hs := Nat.add_le_add hr whole
  rw [Nat.add_right_comm _ (180*_ ),←Nat.add_assoc (_*_),←Nat.mul_add,←census_add,
    ←census_add] at hs
  have he : (fun c => (5+2*single L c)*reserve L c + sumI (fun i => P i c)) =
      fun c => 60 * (5+2*single L c) := by
    funext c
    unfold P
    rw [sumI_mul,← Nat.mul_add,pooled w,Nat.mul_comm]
  have he' : (fun c => count L c * reserve L c + sumI (fun i => Q i c)) =
      (fun c => 60 * count L c) := by
    funext c
    unfold Q
    rw [sumI_mul,← Nat.mul_add,pooled w,Nat.mul_comm]
  rw [he,he',census_mul,census_add,census_const,census_mul,census_mul,census_count] at hs
  change 60*(5*4^d + 2*census 1 1 (single L)) + 180*census 1 1 (idle L) ≤
    5*(60*(2^d * L.length)) + 5*cost L at hs
  omega

theorem split_bill (h : Double L) (w : Five L) (c : Window d) :
    sumI (fun i => bill L i c) + 10*(occupied L c * late L c) ≤
      sumI (fun i => pureBill L i c) + 10*late L c := by
  classical
  by_cases hl : Late L c
  · have a (i : Fin d) : bill L i c ≤ pureBill L i c + 10*flag L i c := by
      by_cases p : pure L i c <;> simp [bill,pureBill,p]
    have v := sumI_mono a
    rw [sumI_add,sumI_mul] at v
    have b := flag_sum L c
    simp only [late,ite_eq_left hl,Nat.mul_one]
    by_cases hz : count L c = 0 <;> simp [emptyAt,occupied,hz] at b ⊢ <;> omega
  have he (i) : bill L i c ≤ pureBill L i c := by
    by_cases hs : strained L i c
    · simp [bill,pureBill,pure_of_early h w hs hl]
    simp [bill,pureBill,flag,hs]
  simpa [late,hl] using sumI_mono he

theorem compensation (h : Double L) (w : Five L) :
    540*4^d + 106*census 1 1 (single L) + 324*census 1 1 (idle L) ≤
      540*(2^d * L.length) + 9*pureCost L := by
  have a := census_mono 1 1 (split_bill h w)
  rw [census_add,census_add,census_mul,census_mul] at a
  change cost L + 10*census 1 1 (fun c => occupied L c * late L c) ≤
    pureCost L + 10*census 1 1 (late L) at a
  have b := census_mono 1 1 (late_single L)
  have l := late_occupied h w
  have s := reserve_bill h w
  omega

end Ternary.Active.Refine.Foot.Offset
