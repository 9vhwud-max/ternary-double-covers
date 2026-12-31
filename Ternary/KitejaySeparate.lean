import Ternary.KitejayFibre

/-! Restore varying labels without changing any frozen section. -/
namespace Ternary.Kitejay
open Cycle Lift
set_option maxHeartbeats 7130000
set_option maxRecDepth 7136

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay
open Skyjay
open Fawnjay
open Rosejay
open Sandjay

def uniform (W : Labels d) (i : Fin d) := ∀ t, W t i=W 0 i

instance uniDec (W : Labels d) (i : Fin d) : Decidable (uniform W i) := by
  unfold uniform
  infer_instance

def fixedMask (W : Labels d) : Bits d := fun i => decide (uniform W i)

def separate (W : Labels d) : Labels d :=
  fun t i => if uniform W i then (if t=0 then 0 else 1) else W t i

def liftPoint (W : Labels d) (y : Bits d) (x : Colors d) : Colors d :=
  fun i => if uniform W i then paint (W 0) y i else x i

theorem varies (W : Labels d) : Varies (separate W) := by
  intro i t
  by_cases p : uniform W i
  · by_cases q : t=0
    · exact ⟨1,by simp [separate,p,q]⟩
    exact ⟨0,by simp [separate,p,q]⟩
  obtain ⟨u,h⟩ := Classical.not_forall.mp p
  by_cases v : W t i=W 0 i
  · exact ⟨u,by simp [separate,p,v,h]⟩
  exact ⟨0,by simp [separate,p,Ne.symm v]⟩

theorem match_pin (W : Labels d) (t : Slot) (y : Bits d) (x : Colors d) :
    pin (fixedMask W) y (observe (separate W t) x) =
      observe (W t) (liftPoint W y x) := by
  funext i
  by_cases p : uniform W i
  · have j := congrFun (observe_paint (W 0) y) i
    simp only [observe] at j
    simpa only [pin,fixedMask,liftPoint,p,p t,decide_true,ite_true,observe] using j.symm
  simp [pin,fixedMask,observe,liftPoint,separate,p]

theorem cover_pin {W : Labels d} {g : Ledger d} (h : Covers W g k) (y : Bits d) :
    Covers (separate W) (portion (fixedMask W) y g) k := by
  intro x
  simp only [portion,match_pin]
  exact h _

end Ternary.Kitejay
