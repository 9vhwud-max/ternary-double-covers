import Ternary.OrbitGlobal

/-! In dimension nine all non-triangular requests clear on their own lines. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Orbit
open Lower Chart SupportCode Carrier
open scoped Classical
variable {L : List (Box 9)} {i j : Fin 9} {x : Window 9} {b : Box 9}
  {B : List (Box 9)} {A : Box 9 → Fin 9 → Window 9 → Nat}

theorem nine (L : List (Box 9)) (x : Window 9) : deg L x ≤ 9 := by
  apply Nat.le_trans _ (Nat.le_of_eq (ones 9))
  apply sumI_mono; intro i; unfold bit; split <;> omega

noncomputable def ask (L : List (Box 9)) (i : Fin 9) (x : Window 9) :=
  if count L x = 2 ∧ allAt i (count L) x ≠ 6 then (deg L x - 1)*bit L x i else 0

noncomputable def give (L : List (Box 9)) (i : Fin 9) (x : Window 9) :=
  if 4 ≤ count L x then (9 - deg L x)*bit L x i else 0

private theorem tally (a b c p q r : Nat)
    (e : a=2 ∨ b=2 ∨ c=2) (m : (a+(b+c))%4 = 2) (s : a+(b+c) ≠ 6)
    (t : 2*a ≤ a+(b+c)) (u : 2*b ≤ a+(b+c)) (v : 2*c ≤ a+(b+c))
    (x : a%2=0) (y : b%2=0) (z : c%2=0) (h : p+q+r ≤ 19) :
    (if a=2 then p-1 else 0) + (if b=2 then q-1 else 0) + (if c=2 then r-1 else 0) ≤
    (if 4≤a then 9-p else 0) + (if 4≤b then 9-q else 0) + (if 4≤c then 9-r else 0) := by
  rcases e with e|e|e
  · rw [ite_eq_left e,ite_eq_right (by omega : b≠2),ite_eq_right (by omega : c≠2),
      ite_eq_left (by omega : 4≤b),ite_eq_left (by omega : 4≤c)]
    omega
  · rw [ite_eq_left e,ite_eq_right (by omega : a≠2),ite_eq_right (by omega : c≠2),
      ite_eq_left (by omega : 4≤a),ite_eq_left (by omega : 4≤c)]
    omega
  rw [ite_eq_left e,ite_eq_right (by omega : a≠2),ite_eq_right (by omega : b≠2),
      ite_eq_left (by omega : 4≤a),ite_eq_left (by omega : 4≤b)]
  omega

private theorem pay (cov : Double L) (u : ask L i x ≠ 0) :
    allAt i (ask L i) x ≤ allAt i (give L i) x := by
  have g : count L x = 2 ∧ allAt i (count L) x ≠ 6 ∧ bit L x i ≠ 0 := by
    unfold ask at u; split at u
    · rename_i t; exact ⟨t.1,t.2,fun h => u (by rw [h,Nat.mul_zero])⟩
    contradiction
  obtain ⟨p,z,_⟩ := cert g.2.2
  have e := triangle cov z
  have m := Corner.line_mod cov x i
  rw [p] at m
  have a := on_line cov i x (some 0)
  have b := on_line cov i x (some 1)
  have c := on_line cov i x (some 2)
  have line (t) : 2 ≤ count L (put x i t) →
      ask L i (put x i t) = (if count L (put x i t) = 2 then deg L (put x i t)-1 else 0) ∧
      give L i (put x i t) = (if 4 ≤ count L (put x i t) then 9-deg L (put x i t) else 0) := by
    intro t2
    have p1 : allAt i (count L) (put x i t) ≠ 6 := by
      simpa only [allAt,put_twice] using g.2.1
    simp [ask,give,p1,bit,field_self,p,z,put_twice,show count L (put x i t) ≠ 0 by omega]
  have star : ask L i (put x i none) = 0 := by simp [ask,z]
  have r : axis x i ≠ none := by intro h; rw [←h,put_back] at z; omega
  have tx : count L (put x i (some 0)) = 2 ∨ count L (put x i (some 1)) = 2 ∨
      count L (put x i (some 2)) = 2 := by
    cases h : axis x i with
    | none => contradiction
    | some t =>
      have t1 : count L (put x i (some t)) = 2 := by rw [←h,put_back,g.1]
      have s : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases s with rfl|rfl|rfl <;> omega
  have bad := g.2.1
  simp only [allAt,sum4,sum3] at a b c e m bad ⊢
  have s0 := line (some 0) (by omega)
  have s1 := line (some 1) (by omega)
  have s2 := line (some 2) (by omega)
  rw [star,s0.1,s1.1,s2.1,s0.2,s1.2,s2.2,Nat.zero_add]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply tally _ _ _ _ _ _ tx <;> omega

theorem self_paid (cov : Double L) (i : Fin 9) :
    census 1 1 (ask L i) ≤ census 1 1 (give L i) := by
  have row (x : Window 9) : allAt i (ask L i) x ≤ allAt i (give L i) x := by
    by_cases h : ∃ v, ask L i (put x i v) ≠ 0
    · obtain ⟨v,u⟩ := h
      simpa only [allAt,put_twice] using pay cov u
    have no (v) : ask L i (put x i v) = 0 := Classical.byContradiction fun z => h ⟨v,z⟩
    simp [allAt,sum4,sum3,no]
  have h := census_mono 1 1 row
  rw [average,average] at h; omega

theorem spare (cov : Double L) (x : Window 9) :
    54 + 18*deg L x + 9*saved L x + 2*sumI (fun i => give L i x) ≤
    54*count L x + 54*emptyAt L x + 18*need L x := by
  by_cases h : 4 ≤ count L x
  case neg =>
    have z (i) : give L i x = 0 := by simp [give,h]
    rw [funext z,sumI_zero]
    have := point cov x; omega
  have z : sumI (fun i => give L i x) = (9-deg L x)*deg L x := by
    simp only [give,h,ite_true,sumI_mul,deg]
  rw [z,saved]
  have t := nine L x
  have m : deg L x = 0 ∨ deg L x = 1 ∨ deg L x = 2 ∨ deg L x = 3 ∨ deg L x = 4 ∨
     deg L x = 5 ∨ deg L x = 6 ∨ deg L x = 7 ∨ deg L x = 8 ∨ deg L x = 9 := by omega
  rcases m with a|a|a|a|a|a|a|a|a|a <;> rw [a] <;> simp <;> omega

end Ternary.Active.Refine.Foot.Offset.Free.Orbit
