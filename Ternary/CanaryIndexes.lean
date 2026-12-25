import Ternary.CanaryAttach

/-! Partition a finite check by the six pair entries of the exceptional letter. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
def Clear (n : Nat) (x y : Seat) :=
  ∀ z : Seat, ∃ F : Flag, F z=true ∧ levelTest n x y F=true

def serial (z : Seat) :=
  z.x.e+2*z.x.f+3*z.x.g+5*z.x.h+7*z.x.i+11*z.x.j

def slab (m i : Nat) : Flag := fun z => decide (serial z%m=i)

theorem by_code {n m i : Nat} (z : Seat) (t : serial z%m=i)
    (e : levelTest n x y (slab m i)=true) :
    ∃ F : Flag, F z=true ∧ levelTest n x y F=true :=
  ⟨slab m i,decide_eq_true t,e⟩

def always : Flag := fun _ => true

theorem by_all {n : Nat} (e : levelTest n x y always=true) : Clear n x y :=
  fun _ => ⟨always,rfl,e⟩

end Ternary.Canary
