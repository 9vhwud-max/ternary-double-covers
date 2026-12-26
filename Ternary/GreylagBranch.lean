import Ternary.GreylagAxes

/-! Track occurrences and nonempty groups separately through four children. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

def size (A : List (List (Box j))) (M : List (Box j)) := total A List.length + M.length
def groups (A : List (List (Box j))) := total A live
def descend (u : Cut) (A : List (List (Box (j+1)))) := A.map (crop u)
def regular (A : List (List (Box j))) := ∀ C∈A, Sound C
def stable (V : List (List (Box (j+1)))) := ∀ C∈V, flat C
open scoped Classical in
noncomputable def toll (V : List (List (Box (j+1)))) :=
  if stable V then 0 else 1

variable {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem regular_children (h : regular V) (u : Cut) : regular (descend u V) := by
  intro C hc
  obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hc
  exact sound_crop (h B hb) _

theorem four_total {α : Type} (X : List α) (f : Cut → α → Nat) :
    four (fun u => total X (f u)) = total X (fun a => four (fun u => f u a)) := by
  induction X with
  | nil => rfl
  | cons x X ih => simp only [total_cons,four_add,ih]

theorem step_cost (V : List (List (Box (j+1)))) (P : List (Box (j+1))) :
    four (fun u => size (descend u V) (crop u P)) = 2*size V P := by
  have he (u : Cut) : total (descend u V) List.length = total V (fun C => (crop u C).length) :=
    by simp [descend,total,Function.comp_def]
  unfold size
  simp only [he,four_add,crop_len,four_total V (fun u C => (crop u C).length)]
  have hx : total V (fun C => 2*C.length) = 2*total V List.length := by
    clear he
    induction V with
    | nil => rfl
    | cons a V ih => rw [total_cons,total_cons,ih,Nat.mul_add]
  rw [hx,Nat.mul_add]

theorem group_sum (V : List (List (Box (j+1)))) :
    four (fun u => groups (descend u V)) =
      total V (fun C => four (fun u => live (crop u C))) := by
  have he (u : Cut) : groups (descend u V) = total V (fun C => live (crop u C)) :=
    by simp [groups,descend,total,Function.comp_def]
  simp only [he]
  exact four_total V (fun u C => live (crop u C))

theorem step_groups (V : List (List (Box (j+1)))) :
    2*groups V+toll V ≤ four (fun u => groups (descend u V)) := by
  rw [group_sum]
  unfold groups
  induction V with
  | nil =>
    have ht : stable ([] : List (List (Box (j+1)))) := by simp [stable]
    rw [toll,ite_eq_left ht]
    exact Nat.le_refl 0
  | cons C V ih =>
    rw [total_cons,total_cons]
    have hc := crop_live C
    by_cases hf : flat C
    · have he : stable (C::V) ↔ stable V := by simp [stable,hf]
      have ht : toll (C::V) = toll V := by unfold toll;split <;> split <;> grind
      omega
    have hv := crop_vary hf
    have ht : toll (C::V) ≤ 1 := by unfold toll; split <;> decide
    omega

end Ternary.Greylag
