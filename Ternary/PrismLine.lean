import Ternary.VaultEnd

namespace Ternary.Prism
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

/-- Only the other starred axes matter for the colour transfer. -/
def Quiet (L : List (Box d)) (i : Fin d) (x : Window d) :=
  ∀ j, i ≠ j → axis x j = none → ¬ changes L i j

theorem sameCarry (odd : field L i x % 2 = 1) (q : Quiet L i x) (a b : Fin 3) :
    carry L (put x i (some a)) = carry L (put x i (some b)) := by
  apply mod_sum
  intro j
  by_cases e : i=j
  · subst j;simp [term,axis_put_self]
  simp only [term,axis_put_other _ _ _ _ e]
  split
  · rename_i u
    have eq (c) : field L j (put x i c) % 2 = field L j x % 2 := by
      apply Classical.byContradiction;intro n
      exact q j e u ⟨x,c,odd,n⟩
    rw [eq,eq]
  rfl

theorem turn (h : Double L) (odd : field L i x % 2 = 1) (q : Quiet L i x)
    (u : Fin 3) : carry L (put x i none) + carry L (put x i (some u)) = 1 := by
  have k := line_carry L x i
  rw [odd] at k
  simp only [allAt,sum4,sum3] at k
  rw [sameCarry odd q 0 u,sameCarry odd q 1 u,sameCarry odd q 2 u] at k
  have t (z) : count L z % 4 + 2*carry L z = 2 := carry_formula h z
  have := t (put x i none)
  have := t (put x i (some u))
  omega

theorem twoHeavy (h : Double L) (odd : field L i x % 2 = 1) (q : Quiet L i x)
    (two : count L (put x i none) = 2) :
    2 ≤ sum3 fun a => dark L (put x i (some a)) := by
  have mult (v) : count L (put x i (some v)) % 4 = 0 := by
    have a : count L (put x i none) % 4 + 2*carry L (put x i none) = 2 := carry_formula h _
    have b : count L (put x i (some v)) % 4 + 2*carry L (put x i (some v)) = 2 :=
      carry_formula h _
    have := turn h odd q v
    omega
  have a := (on_line h i x (some 0)).1
  have b := (on_line h i x (some 1)).1
  have c := (on_line h i x (some 2)).1
  have k := odd_line_mass h x i odd
  simp only [allAt,sum4,sum3,two] at k a b c
  have := mult 0
  have := mult 1
  have := mult 2
  simp only [sum3,dark]
  split <;> split <;> split <;> omega

noncomputable def source (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if axis x i = none ∧ count L x = 2 ∧ field L i x % 2 = 1 ∧ Quiet L i x then 1 else 0

theorem paired (h : Double L) (i : Fin d) :
    2*census 1 1 (source L i) ≤ fund (fun y => axis y i ≠ none) (dark L) := by
  let g := fun y => if axis y i ≠ none then dark L y else 0
  have t (x) : 2*allAt i (source L i) x ≤ allAt i g x := by
    simp only [allAt,sum4,sum3,g,axis_put_self,ne_eq,not_true_eq_false,
      Option.some_ne_none,not_false_eq_true,ite_false,ite_true,Nat.zero_add]
    simp only [source,axis_put_self,Option.some_ne_none,false_and,true_and,
      ite_false,Nat.add_zero]
    split
    · rename_i p
      have quiet : Quiet L i x := by
        intro j e u
        exact p.2.2 j e (by rwa [axis_put_other _ _ _ _ e])
      rw [field_self] at p
      exact twoHeavy h p.2.1 quiet p.1
    omega
  have a := census_mono 1 1 t
  rw [census_mul,average,average] at a
  rw [fund_eq]
  change _ ≤ census 1 1 g
  omega

end Ternary.Prism
