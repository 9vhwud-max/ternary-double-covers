import Ternary.BalanceChargeLower

/-! Reflect only those selected bits which are currently one. -/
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
def sectionMask (A B : Bits d) := fun i => A i || B i

def Disjoint (A B : Bits d) := ∀ i, A i=true → B i=false

def upper (D x : Bits d) := shift D (erase D x)

def localMask (D x : Bits d) := fun i => D i && x i

theorem mirror_terms {A B : Bits d} (n : Disjoint A B) (x : Bits d) :
    let D := sectionMask A B
    let M := localMask D x
    shift M (erase A x)=erase B x ∧
    erase M (erase A x)=erase D x ∧
    shift M (erase M (erase A x))=x := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> funext i <;> have w := n i <;>
    cases e : A i <;> cases k : B i <;> cases r : x i <;>
    simp [sectionMask,localMask,erase,shift,e,k,r] at w ⊢

theorem local_flat {D : Bits d} {f : Bits d → Nat} (h : Flat D f) (x : Bits d) :
    Flat (localMask D x) f := by
  intro i j e m n
  exact h i j e (Bool.and_eq_true_iff.mp m).1 (Bool.and_eq_true_iff.mp n).1

end Ternary.BalanceCost
