import Ternary.FoldBase

namespace Ternary.FoldEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 4000000


def cell (v : Cut) (w : Window 5) : Window 6 := (v,w)

private theorem liftOne (s : Side) (A : List (Box 5)) (i : Fin 5) (v : Cut) (w : Window 5) :
    field (layer s A) i.succ (cell v w) = overlap v s * field A i w := by
  unfold field;rw [layerSum]
  exact total_scale A (fun b => markAt w b i) (overlap v s)

private theorem outerOne (s : Side) (A : List (Box 5)) (w : Window 5) :
    field (layer s A) 0 (at5 w) = isPair s * mass w (tally A) := by
  unfold field;rw [layerSum,mass_tally]
  exact total_scale A (vol w) (isPair s)

private theorem add (A B : List (Box 6)) (w : Window 6) (i : Fin 6) :
    field (A++B) i w = field A i w + field B i w := by simp [field,total]

private theorem fillZero (f : Point 5 → Nat) (i : Fin 5) (w : Window 5) :
    field (Active.Wheel.fill f) i w = 0 := by
  apply (foldSum _ (b:=fun _ => 0) (fun t m => (Active.Wheel.atom f w t m).2 i)).trans
  rw [total_const,Nat.zero_mul]

theorem trace (v : Cut) (w : Window 5) (i : Fin 5) :
    field L i.succ (cell v w) % 2 = field tiles i w % 2 := by
  have a : field raw i w = field tiles i w := by
    have e : field raw i w = field tiles i w + field (Active.Wheel.fill pad) i w := by
      simp [raw,field,total]
    rwa [fillZero,Nat.add_zero] at e
  have z : field empty i w = 0 := fillZero _ _ _
  rw [L,add,add,add,add,liftOne,liftOne,liftOne,liftOne,liftOne,z,a]
  have u : overlap v (.one 0) + overlap v (.omitOne 0) = 1 ∨
      overlap v (.one 0) + overlap v (.omitOne 0) = 3 := by cases v <;> decide +revert +kernel
  simp only [Nat.mul_zero,Nat.add_zero,←Nat.add_mul]
  rcases u with q|q <;> rw [q] <;> omega

def outerMass (w : Window 5) :=
  mass w (fun y => tally tiles y + pad y) + 3*mass w gap

theorem external (w : Window 5) : field L 0 (at5 w) = outerMass w := by
  have e : tally empty = gap := funext (Active.Wheel.tally_fill _)
  simp only [L,add,outerOne,outerMass,funext rawCount,e,isPair,Nat.one_mul,Nat.zero_mul]
  omega

theorem noBack (i : Fin 5) : ¬Path L 0 i.succ := by
  have stop (j : Fin 6) (p : Path L 0 j) : j=0 := by
    induction p with
    | nil => rfl
    | @step j k _ e ih =>
      subst j
      cases k using Fin.cases with
      | zero => rfl
      | succ k =>
        obtain ⟨c,u,_,n⟩ := e
        apply False.elim;apply n
        change field L k.succ (cell u c.2) % 2 = field L k.succ (cell c.1 c.2) % 2
        rw [trace,trace]
  exact fun p => Fin.succ_ne_zero i (stop _ p)

theorem bound : Five L := by
  intro i
  cases i using Fin.cases with
  | zero =>
    have h : component L 0 = fun j => if j=0 then 1 else 0 := by
      funext j;cases j using Fin.cases with
      | zero => simp [component,Path.nil]
      | succ j => simp [component,noBack,Fin.succ_ne_zero]
    rw [h,sumI_delta];decide
  | succ i =>
    have q (j : Fin 6) : component L i.succ j ≤ if j=0 then 0 else 1 := by
      by_cases e : j=0
      · subst j;simp [component,noBack]
      simp only [component,e,ite_false];split <;> decide
    exact sumI_mono q

end Ternary.FoldEx
