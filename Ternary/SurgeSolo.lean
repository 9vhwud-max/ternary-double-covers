import Ternary.SurgeFund

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open Purse OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

/-- A zero with exactly one odd axis, having no outgoing arrows, pays
at least 36 more than the old 48-unit line demand. No five-cap needed. -/
theorem solitary (h : Double L) (z : count L (put x i none) = 0)
    (o : field L i (put x i none) % 2 = 1)
    (off : ∀ j, i ≠ j → field L j (put x i none) % 2 = 0)
    (sink : ∀ j, i ≠ j → ¬ changes L i j) : 36 ≤ extra L i x ∧
      Junction.high L (put x i none) = 1 := by
  have e (u j) (ne : i ≠ j) : field L j (put x i u) % 2 = 0 := by
    have eq : field L j (put (put x i none) i u) % 2 = field L j (put x i none) % 2 := by
      apply Classical.byContradiction;intro a
      exact sink j ne ⟨_,u,o,a⟩
    rwa [put_twice,off j ne] at eq
  have s (u) : serves L i (put x i u) := by
    refine ⟨⟨by rw [field_self]; rwa [field_self] at o,?_⟩,none,by rw [put_twice,z]⟩
    intro j b
    by_cases a : i=j
    · rw [a];exact Nat.le_refl _
    have := e u j a;omega
  have c (u) : crowd L (put x i u) = 1 := by
    have a : vote L (put x i u) = fun j => if j=i then 1 else 0 := by
      funext j
      by_cases b : j=i
      · subst j;simp [vote,s]
      have f : ¬serves L j (put x i u) := fun t => by
        have := t.1.1;have := e u j (Ne.symm b);omega
      simp [vote,f,b]
    rw [crowd,a,sumI_delta]
  have p (v : Fin 3) : count L (put x i (some v)) ≠ 0 := by
    have a := odd_unique h i x (by rwa [field_self] at o)
    simp only [allAt,sum4,sum3,emptyAt,z,ite_true] at a
    rcases (by omega : v=0 ∨ v=1 ∨ v=2) with rfl|rfl|rfl <;> intro bad <;>
      simp only [bad,ite_true] at a <;> omega
  have q (u) : allAt i (quoteAt L) (put x i u) = 84 := by
    simp only [allAt,sum4,sum3,quoteAt,put_twice,z,p,c,ite_true,ite_false];rfl
  have g (v : Fin 3) :
      28 ≤ give L (Junction.net L) 3 (backing L) i (put x i (some v)) := by
    have a : ¬ Red L i (put x i (some v)) := fun r => by have := r.2;rw [q] at this;omega
    have b : ¬ Gold L i (put x i (some v)) := fun r => a r.1
    have k : ¬ Junction.Bridge L i (put x i (some v)) := fun r => b r.1
    simp [give,p,vote,s,Junction.net,c,pay36,tariff,a,b,Junction.discount,k]
  have a : allAt i (Junction.demand L i) x = 48 := by
    rw [allAt,sum4,sum3]
    simp [Junction.demand,q,Front.draw,p,z,c,vote,s,ask36]
  have := g 0
  have := g 1
  have := g 2
  refine ⟨?_,ite_eq_left ⟨z,i,s none,by rw [q];decide⟩⟩
  rw [extra,a,allAt,sum4,sum3]
  omega

end Ternary.Surge
