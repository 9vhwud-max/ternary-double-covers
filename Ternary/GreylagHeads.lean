import Ternary.GreylagStrict

/-! Project a block to a whole head group. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

variable {V : List (Block j d)} {P : List (Box (d+j))}

def heads (V : List (Block j d)) (w : Window d) :=
  V.map fun a => if mark w a.2=1 then a.1 else []

def selected (j : Nat) (P : List (Box (d+j))) (w : Window d) :=
  (P.filter fun b => mark w (separate d j b).2 == 1).map fun b => (separate d j b).1

theorem mark_choice (w : Window d) (b : Box d) :
    mark w b=0 ∨ mark w b=1 := by unfold mark;omega

theorem heads_cons (a : Block j d) (V : List (Block j d)) (w : Window d) :
    heads (a::V) w = (if mark w a.2=1 then a.1 else []) :: heads V w := rfl

theorem heads_regular (v : Valid V) (w : Window d) : regular (heads V w) := by
  intro C hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  have hp := v a ha
  split
  · exact pure_sound hp.1 hp.2.1
  · exact sound_nil _

theorem heads_groups (v : Valid V) (w : Window d) :
    groups (heads V w) = active V w := by
  unfold groups active
  induction V with
  | nil => rfl
  | cons a V ih =>
    have ht := ih (fun b hb => v b (by simp [hb]))
    have hp := (v a List.mem_cons_self).2.2
    rw [heads_cons,total_cons,total_cons,ht]
    rcases mark_choice w a.2 with e|e <;> simp [e,live,Nat.ne_of_gt hp]

theorem heads_cost (V : List (Block j d)) (w : Window d) :
    total (heads V w) List.length = ordinary V w := by
  unfold ordinary
  induction V with
  | nil => rfl
  | cons a V ih =>
    rw [heads_cons,total_cons,total_cons,ih]
    rcases mark_choice w a.2 with e|e <;> simp [e]

theorem selected_cost (j : Nat) (P : List (Box (d+j))) (w : Window d) :
    (selected j P w).length = masks j P w := by
  unfold selected masks
  induction P with
  | nil => rfl
  | cons b P ih =>
    rw [total_cons]
    rcases mark_choice w (separate d j b).2 with e|e <;>
      simp [e] at ih ⊢ <;> omega

end Ternary.Greylag
