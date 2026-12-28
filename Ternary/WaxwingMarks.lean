import Ternary.WaxwingMetric

/-! Every marked panel window has exactly two marks. -/
namespace Ternary.Waxwing
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A B P : List (Box d)} {a b c : Box d}

theorem all_star {B : List (Box (d+1))} {a} (h : Single B a) :
    crop none B=Row B := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have v := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    rw [crop,h b List.mem_cons_self,ite_eq_left ((by decide : ∀ a, shows none (.one a)=1) _),v]
    rfl

theorem count_eq (h : Panel A) (p : Twice A) (m : b∈A)
    {w : Window d} (hw : mark w b=1) : total A (mark w)=2 := by
  induction d with
  | zero =>
    have y := p ()
    have u : tally A ()=A.length := by
      change total A (fun _ => 1)=_
      rw [total_const,Nat.one_mul]
    have z:=List.length_pos_of_mem m
    change total A (fun _ => 1)=2
    rw [total_const,Nat.one_mul];omega
  | succ j ih =>
    obtain ⟨u,w⟩ := w
    rw [peel] at hw
    have hx := Nat.eq_one_of_mul_eq_one_right hw
    have hy := Nat.eq_one_of_mul_eq_one_left hw
    rw [mark_crop]
    refine ih (panel_sub h (crop_row _ u)) ?_ (crop_mem m _ hx) hy
    cases u with
    | some a => exact project_twice p a
    | none =>
      rcases fork h with g|⟨a,g⟩
      · have t : shows none b.1=0 := by
          have q := g b m
          cases e : b.1 <;> simp [e,zed] at q
          exact (by decide : ∀ x, shows none (.omitOne x)=0) _
        omega
      rw [all_star g,←singleton_row g]
      exact project_twice p a

theorem marks (h : Panel A) (p : Twice A) (w : Window d) :
    total A (mark w)≤2 := by
  by_cases q : ∃ b∈A, mark w b=1
  · obtain ⟨b,m,e⟩ := q
    exact Nat.le_of_eq (count_eq h p m e)
  have e := total_le A (mark w) (fun _ => 0) (fun b m => by
    have z : mark w b≠1 := fun u => q ⟨b,m,u⟩
    unfold mark at *;omega)
  rw [total_const,Nat.zero_mul] at e;omega

end Ternary.Waxwing
