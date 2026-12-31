import Ternary.MaskGateCut

/-! A reserve cannot charge the zero side of a dropping bit. -/
namespace Ternary.MaskFace
open Cycle Lift
set_option maxHeartbeats 8780000
set_option maxRecDepth 8786

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
structure Watch (h r : Bits d → Nat) : Prop where
  pay : ∀ x, r x≤h x
  shut : ∀ x i, x i=false → h x=1 → h (put x i true)=0 → ∀ y : Bits d, y i=false → r y=0

theorem cut_watch {h r : Bits (d+1) → Nat} (p : Watch h r) (b : Bool) :
    Watch (fun x => h (grow b x)) (fun x => r (grow b x)) := by
  refine ⟨fun _ => p.pay _,?_⟩
  intro x i e u v y m
  rw [←MaskGate.split] at v
  exact p.shut _ i.succ (by rw [tail,e]) u v _ (by rw [tail,m])

end Ternary.MaskFace
