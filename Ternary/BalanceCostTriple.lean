import Ternary.BalanceCostMasks

/-! The two sampled masses and the complementary mass add to three full masses. -/
namespace Ternary.BalanceCost
open Cycle Lift
set_option maxHeartbeats 8170000
set_option maxRecDepth 8176

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}
open TagProjection
open Bronzejay (Twice Balanced)
open Fernjay (erase mirror)
open BalanceWeight (mix Outside faces)
open BalanceFloor (chosen)
open BalanceCharge (projected)
theorem twice_sampled {A B : Bits d} (n : Disjoint A B) (f : Bits d → Nat)
    (p : Flat (sectionMask A B) f) (x : Bits d) :
    f (erase A x)+f (erase B x)+f (upper (sectionMask A B) x)=
      f x+f x+f (shift (sectionMask A B) x) := by
  obtain ⟨u,v,w⟩ := mirror_terms n x
  have a := mirror _ _ (local_flat p x) (erase A x)
  rw [u,w,v] at a
  have b := mirror _ _ p x
  unfold upper
  omega

theorem bill_eq {A B : Bits d} (n : Disjoint A B) (f : Bits d → Nat)
    (p : Flat (sectionMask A B) f) :
    area (fun x => f (erase A x))+area (fun x => f (erase B x))+
    area (fun x => f (upper (sectionMask A B) x))=3*area f := by
  have q := congrArg (area (n:=d)) (funext (twice_sampled n f p))
  rw [Marshjay.add,Marshjay.add,Marshjay.add,Marshjay.add,translate] at q
  omega

end Ternary.BalanceCost
