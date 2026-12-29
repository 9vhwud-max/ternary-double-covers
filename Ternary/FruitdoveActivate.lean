import Ternary.FruitdoveTurn

/-! Activate any prescribed axis and factor the marking test. -/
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
theorem activate (v : axis q k≠none) (x : Window d) :
    ∃ z, Step q x z ∧ Turn q x z k := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    obtain ⟨t,q⟩ := q
    obtain ⟨s,x⟩ := x
    cases k using Fin.cases with
    | zero =>
      change t≠none at v
      cases t with
      | none => contradiction
      | some i =>
        refine ⟨(perm i s,x),.inl ⟨i,rfl,rfl,rfl⟩,⟨i,rfl,rfl⟩,?_⟩
        intro j
        cases j using Fin.cases with
        | zero => exact fun m => False.elim (m rfl)
        | succ j => intro;rfl
    | succ k =>
      obtain ⟨y,e,b,w⟩ := ih (q:=q) (k:=k) v x
      refine ⟨(s,y),.inr ⟨rfl,e⟩,b,?_⟩
      intro j
      cases j using Fin.cases with
      | zero => intro;rfl
      | succ j => exact fun n => w j (fun m => n (congrArg Fin.succ m))

theorem instruction (a b : Box d) (k : Fin d) :
    axis (plan a b) k=mode (axis a k) (axis b k) := by
  induction d with
  | zero => exact Fin.elim0 k
  | succ d ih =>
    obtain ⟨s,a⟩ := a
    obtain ⟨t,b⟩ := b
    cases k using Fin.cases with
    | zero => rfl
    | succ k => exact ih a b k

theorem marked : Mark a b x ↔ ∀ i, On (axis a i) (axis b i) (axis x i) := by
  induction d with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ => rfl⟩
  | succ d ih =>
    obtain ⟨s,a⟩ := a
    obtain ⟨t,b⟩ := b
    obtain ⟨v,x⟩ := x
    rw [Forktail.mark,ih]
    constructor
    · intro w i
      cases i using Fin.cases with
      | zero => exact w.1
      | succ i => exact w.2 i
    exact fun w => ⟨w 0,fun i => w i.succ⟩

end Ternary.Fruitdove
