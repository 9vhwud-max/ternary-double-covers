import Ternary.SurgeMixed

namespace Ternary.Surge
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open OuterPay Active.Refine.Foot
open scoped Classical
set_option maxHeartbeats 4000000

open Prism

/-- Even at a nonterminal axis, a source always has a second star. -/
theorem companion {d : Nat} {A : List (Box d)} (h : Double A)
    {x : Window d} {i : Fin d} (s : axis x i = none) (n : count A x = 2)
    (o : field A i x % 2 = 1) : ∃ j, i ≠ j ∧ axis x j = none := by
  apply Classical.byContradiction;intro bad
  have a : term A x = fun j => field A i x * (if j = i then 1 else 0) := by
    funext j
    by_cases e : j = i
    · subst j;simp [term,s]
    have b : axis x j ≠ none := fun f => bad ⟨j,Ne.symm e,f⟩
    simp [term,b,e]
  have k : count A x % 4 + 2*carry A x = 2 := carry_formula h x
  rw [carry,a,sumI_mul,sumI_delta,Nat.mul_one,o,n] at k
  omega

private theorem replaceAt {n : Nat} (x : Window (n+1)) (i : Fin (n+1))
    (s : axis x i = none) : extendAt (shrink x i) i none = x := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i;change x.1 = none at s;rw [←s];rfl
  | succ n ih =>
    cases i using Fin.cases with
    | zero => change x.1 = none at s;rw [←s];rfl
    | succ j =>
      change (x.1, extendAt (shrink x.2 j) j none) = x
      rw [ih _ _ s];rfl

variable {L : List (Box 6)}

/-- No hidden source in the five-cycle, for any completion. -/
theorem silent (v : Visible L) (h : Double L) (i : Fin 5) (x : Window 6) :
    source L i.succ x = 0 := by
  unfold source
  split
  · rename_i p
    exfalso
    obtain ⟨j,e,b⟩ := companion h p.1 p.2.1 p.2.2.1
    have q := p.2.2.2 j e b
    cases j using Fin.cases with
    | succ j => exact q (arrows v i j (fun a => e (congrArg Fin.succ a)))
    | zero =>
      by_cases f : i=4
      · subst i;exact q (escape v h)
      have t : ∀ j : Fin 5, j ≠ 4 → oddSlice Mixed.B j none = [] := by decide +kernel
      obtain ⟨u,y⟩ := x
      change u = none at b
      subst u
      have r : count Mixed.B y = 2 := (v.marks y).symm.trans p.2.1
      have a := oddSlice_count Mixed.B i (shrink y i) none
      rw [replaceAt y i p.1,t i f,r] at a
      exact (by decide : ¬(0:Nat)=2) a
  rfl

theorem test (v : Visible L) (h : Double L) (w : Five L) (y : Window 5) :
    source L 0 (none,y) = activeTest Mixed.B y := by
  have q : Quiet L 0 (none,y) := by
    intro j ne _
    cases j using Fin.cases with
    | zero => exact False.elim (ne rfl)
    | succ j => exact Surge.terminal v h w j
  simp only [source,activeTest,v.marks,v.flip h,q,axis,Fin.cases_zero,true_and,and_true]

end Ternary.Surge
