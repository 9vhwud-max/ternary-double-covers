import Ternary.MotmotFee

/-! One more unit at a source without simultaneous singleton sides. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


noncomputable def bill (L U : List (Box (d+1))) (i j : Fin (d+1)) :=
  if Exit L U i j then fee L i j else 0

noncomputable def premium (A : List (Box d)) (i : Fin d) :=
  if Separate A (Solo A) i then 1 else 0

noncomputable def demand (L U : List (Box (d+1))) (i : Fin (d+1)) :=
  if Separate L (Solo L) i ∨ singlesAt L i≤8 then deficit L U i + premium L i else 0

def capacity (A : List (Box d)) (i : Fin d) :=
  (singlesAt A i-2)*(singlesAt A i/3)

theorem weighted {α : Type} (T : List α) (x : α → Prop) (w : α → Nat) :
    total T (fun a => if x a then w a else 0) = total (T.filter (fun a => decide (x a))) w := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    by_cases h : x a <;> simp [List.filter,h,ih]

theorem row_bound (g : Minimal L U) (m : Solo L i)
    (T : List (Fin (d+1))) (a : ∀ j, Solo L j → j∈T) :
    demand L U i ≤ total T (bill L U i) := by
  unfold bill
  rw [weighted]
  obtain ⟨B,t,h⟩ := buy L i (T.filter (fun j => decide (Exit L U i j)))
  have e := repair g (fun y hy => List.mem_filter.mpr
    ⟨a y (g.target hy),decide_eq_true hy⟩) h
  unfold demand premium
  by_cases z : Separate L (Solo L) i
  · rw [ite_eq_left (.inl z),ite_eq_left z,←t]
    exact g.isolated m e z
  rw [ite_eq_right z,←t,Nat.add_zero (deficit L U i)]
  split
  · next b => exact g.cost m e (b.resolve_left z)
  omega

end Ternary.Motmot
