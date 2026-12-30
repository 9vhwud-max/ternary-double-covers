import Ternary.HumminghawkIntersect

/-! Separated templates give no cross terms. -/
namespace Ternary.Humminghawk
open Lower Chart
set_option maxHeartbeats 5320000
set_option maxRecDepth 5326

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird

theorem miss (h : strip e w=1) (q : Separated e f) (m : Fit f D) :
    total D (vol w)=0 := by
  induction D with
  | nil => rfl
  | cons c D ih =>
    have z : vol w c=0 := by
      apply Classical.byContradiction;intro n
      obtain ⟨r,i,j⟩ := common_window h (m c List.mem_cons_self) n
      rw [q r i] at j
      contradiction
    rw [total_cons,z,Nat.zero_add,ih (fun b p => m b (List.mem_cons_of_mem _ p))]

theorem off_strip (h : strip e w=1) (q : Separated e f) (m : Fit f D) :
    bit D w=0 := by simp [bit,miss h q m]

theorem apart_masks (h : Mixed V.flatten M) (m : A∈V) (k : b∈A) :
    ∀ c∈M, ¬Meet b c := by
  rintro c t ⟨x,a,u⟩
  have := h x
  have := tally_mem (List.mem_flatten.mpr ⟨A,m,k⟩) a
  have := tally_mem t u
  omega

end Ternary.Humminghawk
