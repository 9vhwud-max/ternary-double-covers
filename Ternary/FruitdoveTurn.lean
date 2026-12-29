import Ternary.CitrineDiscount

/-! An active coordinate determines a unique neighbour. -/
namespace Ternary.Fruitdove
open Lower Chart
set_option maxHeartbeats 4010000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
def Turn (q x y : Window d) (k : Fin d) : Prop :=
  (∃ i, axis q k=some i ∧ axis y k=perm i (axis x k)) ∧
  ∀ j, j≠k → axis y j=axis x j

theorem identify (e : Step q x y) : ∃ k, Turn q x y k := by
  induction d with
  | zero => exact False.elim e
  | succ d ih =>
    obtain ⟨t,q⟩ := q
    obtain ⟨a,x⟩ := x
    obtain ⟨b,y⟩ := y
    rw [Step] at e
    rcases e with ⟨i,rfl,rfl,rfl⟩|⟨rfl,e⟩
    · refine ⟨0,⟨i,rfl,rfl⟩,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => exact fun h => False.elim (h rfl)
      | succ j => intro; rfl
    obtain ⟨k,h,w⟩ := ih e
    refine ⟨k.succ,h,?_⟩
    intro j
    cases j using Fin.cases with
    | zero => intro; rfl
    | succ j => exact fun h => w j (fun n => h (congrArg Fin.succ n))

theorem turn_eq (e : Turn q x y k) (v : Turn q x z k) : y=z := by
  have ext {n : Nat} {s t : Window n} (m : ∀ i, axis s i=axis t i) : s=t := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact Prod.ext (m 0) (ih (s:=s.2) (t:=t.2) (fun i => m i.succ))
  apply ext
  intro i
  by_cases u : i=k
  · subst i
    obtain ⟨⟨i,p,b⟩,_⟩ := e
    obtain ⟨⟨l,r,c⟩,_⟩ := v
    have := Option.some.inj (p.symm.trans r)
    subst l
    exact b.trans c.symm
  exact (e.2 i u).trans (v.2 i u).symm

theorem differs (e : Turn q x y k) : axis y k≠axis x k := by
  obtain ⟨⟨i,_,w⟩,_⟩ := e
  rw [w]
  exact Crowtit.flip_ne i _

end Ternary.Fruitdove
