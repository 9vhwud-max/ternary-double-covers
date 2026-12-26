import Ternary.GreylagCarry

/-! A varying group reaches three branches instead of two. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

def four (f : Cut → Nat) :=
  f (some 0)+f (some 1)+f (some 2)+f none

def live {α : Type} (B : List α) := if B.length=0 then 0 else 1

variable {B : List (Box (j+1))}

theorem faces (s : Side) : four (fun u => shows u s)=2 := by
  cases s <;> rename_i x <;> revert x <;> decide

theorem spread (s t : Side) (e : s≠t) :
    3 ≤ four (fun u => max (shows u s) (shows u t)) := by
  cases s <;> cases t <;> rename_i x y <;> revert x y <;> decide

theorem four_mono {f g : Cut → Nat} (h : ∀ u, f u ≤ g u) : four f ≤ four g :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (h _) (h _)) (h _)) (h _)

theorem four_add (f g : Cut → Nat) :
    four (fun u => f u+g u)=four f+four g := by simp only [four];omega

theorem crop_len (B : List (Box (j+1))) :
    four (fun u => (crop u B).length)=2*B.length := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have he (u : Cut) : (crop u (b::B)).length =
        shows u b.1 + (crop u B).length := by
      rw [crop]
      by_cases e : shows u b.1=1
      · simp [e,Nat.add_comm]
      have z : shows u b.1=0 := by unfold shows at e ⊢; omega
      simp [z]
    simp only [he,four_add,faces,ih,List.length_cons]
    omega

theorem crop_mem {b : Box (j+1)} (hb : b∈B) (u : Cut) (h : shows u b.1=1) :
    b.2 ∈ crop u B := by
  induction B with
  | nil => cases hb
  | cons a A ih =>
    rcases List.mem_cons.mp hb with e|e
    · subst a; simp [crop,h]
    have := ih e
    rw [crop]
    split <;> simp [this]

theorem crop_shows {b : Box (j+1)} (hb : b∈B) (u : Cut) :
    shows u b.1 ≤ live (crop u B) := by
  by_cases e : shows u b.1=1
  · have hx := List.length_pos_of_mem (crop_mem hb u e)
    unfold live; split <;> omega
  unfold shows at e ⊢
  omega

theorem crop_live (B : List (Box (j+1))) :
    2*live B ≤ four (fun u => live (crop u B)) := by
  cases B with
  | nil => exact Nat.zero_le _
  | cons b B =>
    have ht := four_mono (f:=fun u => shows u b.1)
      (g:=fun u => live (crop u (b::B)))
      (fun u => crop_shows List.mem_cons_self u)
    rw [faces] at ht
    simpa [live] using ht

theorem crop_vary (hf : ¬flat B) :
    2*live B + 1 ≤ four (fun u => live (crop u B)) := by
  apply Classical.byContradiction
  intro he
  apply hf
  intro b hb a ha
  apply Classical.byContradiction
  intro e
  have ht := four_mono (f:=fun u => max (shows u b.1) (shows u a.1))
    (g:=fun u => live (crop u B)) (fun u =>
      Nat.max_le.mpr ⟨crop_shows hb u,crop_shows ha u⟩)
  have := Nat.le_trans (spread _ _ e) ht
  apply he
  unfold live at *
  split <;> omega

end Ternary.Greylag
