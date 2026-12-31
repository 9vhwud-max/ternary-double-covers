import Ternary.TraceListSignals

/-! Elimination of one observation by a witness vanishing on the rest. -/
namespace Ternary.TraceList
open Cycle Lift
set_option maxHeartbeats 10340000
set_option maxRecDepth 10346

variable {α : Type} {U V : (α → Bool) → Prop} {B D : List α} {x y : α}
variable {f g : α → Bool}
theorem cut (u : Linear U) (v : Free U B) (p : U f)
    (s : f x=true) (m : Null B f) : Free (reduceAt U x) B := by
  induction B with
  | nil => exact True.intro
  | cons y B ih =>
    obtain ⟨⟨g,k,l,h⟩,q⟩ := v
    refine ⟨?_,ih q (fun i r => m i (List.mem_cons_of_mem _ r))⟩
    cases e : g x with
    | false => exact ⟨g,⟨k,e⟩,l,h⟩
    | true =>
      refine ⟨fun z => f z ^^ g z,⟨u p k,?_⟩,?_,?_⟩
      · change (f x ^^ g x)=false
        rw [e,s]; rfl
      · change (f y ^^ g y)=true
        rw [m y (by simp),l]; rfl
      intro i r
      change (f i ^^ g i)=false
      rw [m i (List.mem_cons_of_mem _ r),h i r]
      rfl

end Ternary.TraceList
