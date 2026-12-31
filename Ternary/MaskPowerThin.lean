import Ternary.MaskForceWatch

/-! At most one marked bit needs no restriction on competitors. -/
namespace Ternary.MaskPower
open Cycle Lift
set_option maxHeartbeats 8870000
set_option maxRecDepth 8876

open Marshjay
open Larkjay (put same)
variable {d : Nat}
open MaskGate (Rule Sub bot top compare)
open MaskFace (Watch)
open MaskAim (Mild Steady)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (special sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSpot (prod)
open MaskSlope (frame score project)
open MaskSource (mask trace Seen Guard)
open MaskLine (price charge)
open MaskForce (save Reads)
def Wide (M : Bits d) := ∃ i j, i≠j ∧ M i=true ∧ M j=true

theorem low {M : Bits d} {h : Bits d → Nat} (p : ¬ Wide M) (a : Reads M h)
    (x : Bits d) (t : ¬ Sub M x) : h bot=h x ∧ save M h x=0 := by
  refine ⟨a _ _ ?_,ite_eq_right t⟩
  intro i u
  cases k : x i
  · rfl
  apply False.elim
  apply t
  intro j v
  have b : i=j := Classical.byContradiction fun n => p ⟨i,j,n,u,v⟩
  rw [←b,k]

theorem price_pair {M : Bits d} {h : Bits d → Nat} (p : ¬ Wide M) (a : Reads M h)
    (x : Bits d) : 2*h bot+(save M h x+save M h (shift top x))≤
        2*(h x+h (shift top x)) := by
  have m := MaskForce.pay M h x
  have n := MaskForce.pay M h (shift top x)
  by_cases t : Sub M x
  · by_cases u : Sub M (shift top x)
    · have r (i) (j : M i=true) : False := by
        have b := u i j
        simp [top,shift,t i j] at b
      have A : h bot=h x := a _ _ fun i j => (r i j).elim
      have B : h bot=h (shift top x) := a _ _ fun i j => (r i j).elim
      omega
    obtain ⟨b,c⟩ := low p a _ u
    omega
  obtain ⟨b,c⟩ := low p a _ t
  omega

end Ternary.MaskPower
