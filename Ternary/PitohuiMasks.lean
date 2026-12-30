import Ternary.PitohuiPort

/-! Signed invisibility of masks avoiding one fitted occurrence. -/
namespace Ternary.Pitohui
open Lower Chart
set_option maxHeartbeats 5290000
set_option maxRecDepth 5296

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush

theorem invisible (h : Matches e b) (q : ¬Meet b c) :
    scan e false (dots c)=scan e true (dots c) := by
  induction d with
  | zero => exact False.elim (q ⟨(),rfl,rfl⟩)
  | succ d ih =>
    rw [dots_split,dots_split]
    by_cases a : letters e.1 c.1 = port e.1 none * shows none c.1
    · simp only [a,Bool.not_true,Bool.not_false,Nat.add_comm]
    obtain ⟨v,hv,gv⟩ := common_slot e.1 b.1 c.1 h.1 a
    have n : ¬Meet b.2 c.2 := by
      rintro ⟨p,hp,gp⟩
      exact q ⟨(v,p),by simp [hit,hv,hp],by simp [hit,gv,gp]⟩
    simp only [Bool.not_true,Bool.not_false,ih h.2 n]

theorem masks (h : Matches e b) (q : ∀ c∈M, ¬Meet b c) :
    scan e false (fun w => total M (mark w))=scan e true (fun w => total M (mark w)) := by
  induction M with
  | nil => simp [total,scan_zero]
  | cons c M ih =>
    have z := invisible h (q c List.mem_cons_self)
    unfold dots at z
    simp only [total_cons,scan_add,z,ih (fun _ m => q _ (List.mem_cons_of_mem _ m))]

end Ternary.Pitohui
