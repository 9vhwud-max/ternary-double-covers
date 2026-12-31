import Ternary.BalanceCostTriple

/-! Two distinct marks on each projected column. -/
namespace Ternary.BalanceSupport
open Cycle Lift
set_option maxHeartbeats 8180000
set_option maxRecDepth 8186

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
open BalanceCost (sectionMask upper)
def Mark (E : Bits d) (e r w : Colors d) :=
  sectionMask (chosen E e w) (chosen E r w)

def Valid (E : Bits d) (e r : Colors d) :=
  ∀ i, E i=true → e i≠r i

def Affine (W : Atlas d) (g : Tables d) (E : Bits d) (e r : Colors d) :=
  ∀ s, Flat (Mark E e r (W s)) (g s)

theorem marked (E : Bits d) (e r w : Colors d) (i : Fin d) :
    Mark E e r w i=true ↔ E i=true ∧ (w i=e i ∨ w i=r i) := by
  simp only [Mark,sectionMask,chosen,special,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq]
  grind

theorem separate {E : Bits d} {e r : Colors d} (m : Valid E e r) (w : Colors d) :
    BalanceCost.Disjoint (chosen E e w) (chosen E r w) := by
  intro i k
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
  have h : w i=e i := of_decide_eq_true v
  have t : w i≠r i := fun z => m i u (h.symm.trans z)
  simp [chosen,special,t]

end Ternary.BalanceSupport
