import Ternary.IcterineColumn

/-! A row of degree at most two by transposition. -/
namespace Ternary.Icterine
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem transpose {α : Type} (S T : List α) (f : α → α → Nat) :
    total S (fun a => total T (f a)) = total T (fun b => total S (fun a => f a b)) := by
  induction S with
  | nil => simp [total_const]
  | cons a S ih => simp only [total_cons,total_plus,ih]

theorem count_filter {α : Type} (S : List α) (f : α → Bool) :
    total S (fun a => if f a then 1 else 0) = (S.filter f).length := by
  induction S with
  | nil => rfl
  | cons a S ih =>
    cases e : f a <;> simp [List.filter,e,ih,Nat.add_comm]

theorem select_row {α : Type} (T : List α) (r : α → α → Bool) (nz : T≠[])
    (q : ∀ x∈T, (T.filter (fun y => r y x)).length ≤ 2) :
    ∃ x∈T, (T.filter (r x)).length≤2 := by
  apply Classical.byContradiction
  intro e
  have h : total T (fun _ => 3) ≤
      total T (fun a => total T (fun b => if r a b then 1 else 0)) := by
    apply total_le
    intro a ha
    rw [count_filter]
    exact Nat.lt_of_not_ge (fun hn => e ⟨a,ha,hn⟩)
  have g : total T (fun b => total T (fun a => if r a b then 1 else 0)) ≤
      total T (fun _ => 2) := by
    apply total_le
    intro b hb
    rw [count_filter]
    exact q b hb
  rw [transpose T T (fun a b => if r a b then 1 else 0),total_const] at h
  rw [total_const] at g
  have := List.length_pos_iff.mpr nz
  omega

end Ternary.Icterine
