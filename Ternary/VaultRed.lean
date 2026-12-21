import Ternary.VaultRays
/-! The central five red lines are pure; none has the 245 discount. -/
namespace Ternary.VaultEx
open Active Active.Refine Chart Lower Corner SupportCode Active.Refine.Foot.Offset
open Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.HubBox
open scoped Classical
set_option maxHeartbeats 800000

private theorem rivals (i : Fin 5) :
    sumI (rival L i.succ (arm i none)) = 4 := by
  have z : rival L i.succ (arm i none) 0 = 0 := ite_eq_right (fun t => noBack i t.1)
  have r : (fun j : Fin 5 => rival L i.succ (arm i none) j.succ) =
      fun j => if j=i then 0 else 1 := by
    funext j
    by_cases e : j=i
    · rw [ite_eq_left e]
      have p := beam i j
      rw [ite_eq_left e] at p
      exact ite_eq_right (fun t => by have := t.2.1;omega)
    rw [ite_eq_right e]
    refine ite_eq_left ⟨paths j i,by rw [beam,ite_eq_right e],some 0,?_⟩
    change serves L j.succ (put (put x i.succ none) i.succ (some 0))
    rw [put_twice,show put x i.succ (some 0) = x from central i]
    exact centerService j
  rw [sumI,z,r]
  exact (by decide +kernel : ∀ a : Fin 5, 0 + sumI (fun j => if j=a then 0 else 1) = 4) i

private theorem pure335 (i : Fin 5) : pure L i.succ (arm i none) := by
  refine ⟨⟨keep (centerService i) none,masses i none,degrees i none,rivals i,?_⟩,
    axis_put_self x i.succ none,?_⟩
  · refine ⟨none,some 1,some 2,some 0,by decide,?_⟩
    have eq (u : Cut) : put (arm i none) i.succ u = arm i u := put_twice x i.succ none u
    simp only [eq]
    exact ⟨masses i none,masses i (some 1),masses i (some 2),masses i (some 0),degrees i none,
      Or.inr (Or.inl ⟨degrees i (some 1),degrees i (some 2),degrees i (some 0)⟩)⟩
  intro j hj
  cases j using Fin.cases with
  | zero => rw [watch] at hj;exact False.elim ((by decide : (0:Nat)≠1) hj)
  | succ j =>
    rw [beam] at hj
    by_cases e : j=i
    · rw [e]
    rw [ite_eq_right e] at hj;exact False.elim ((by decide : (0:Nat)≠1) hj)

private theorem weak335 (i : Fin 5) : OuterPay.Weak L i.succ (arm i none) := by
  have eq (u : Cut) : put (arm i none) i.succ u = arm i u := put_twice x i.succ none u
  have v (u) : vote L (arm i u) i.succ = 1 := ite_eq_left (keep (centerService i) u)
  refine ⟨keep (centerService i) none,masses i none,?_⟩
  simp only [allAt,sum4,sum3,eq,OuterPay.send,OuterPay.ask,OuterPay.surplusMark,
    masses,degrees,v]
  decide

private theorem quotes335 (i : Fin 5) :
    allAt i.succ (quoteAt L) x = 28 ∧ allAt i.succ (Junction.steps L) x = 2 := by
  have eq (u : Cut) : put x i.succ u = arm i u := rfl
  simp only [allAt,sum4,sum3,eq,quoteAt,Junction.steps,masses,degrees]
  decide

theorem gold (i : Fin 5) : Gold L i.succ x :=
  ⟨⟨⟨none,weak335 i⟩,by rw [(quotes335 i).1];decide⟩,none,pure335 i⟩

theorem bill24 : Junction.bill L x = 24 := by
  have pos : count L x=2 := by rw [←central 0];exact masses 0 (some 0)
  have d : crowd L x=5 := by rw [←central 0];exact degrees 0 (some 0)
  have n : ¬Red L 0 x := by
    intro p
    have a := (Front.active p.1).1.1
    rw [←central 0,watch] at a;exact (by decide : (0:Nat)≠1) a
  have r : rich L x = 5 := by
    unfold rich
    rw [sumI,ite_eq_right (fun t => n t.1)]
    have a : (fun i : Fin 5 => if Gold L i.succ x then 1 else 0) =
        fun _ => 1 := funext (fun i => ite_eq_left (gold i))
    rw [a];rfl
  have e : Front.degree L x = 5 := by
    have := Front.subset L x
    have := Front.limited L x
    omega
  have a : over L x = 24 := by
    unfold over
    rw [pos,d,e,r];decide
  have no (i : Fin 6) : ¬Junction.Bridge L i x := by
    intro b
    cases i using Fin.cases with
    | zero => exact n b.1.1
    | succ j => have := b.2.2;rw [(quotes335 j).2] at this;exact (by decide : (2:Nat)≠5) this
  have z : Junction.returned L x = 0 := by
    simp [Junction.returned,pos,Junction.discount,no,sumI_zero]
  rw [Junction.bill,a,z]

end Ternary.VaultEx
