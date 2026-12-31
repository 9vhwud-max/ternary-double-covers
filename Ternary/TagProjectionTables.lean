import Ternary.TagFibreRigid

/-! Binary multiplicity tables on six slots. -/
namespace Ternary.TagProjection
open Cycle Lift
set_option maxHeartbeats 7770000
set_option maxRecDepth 7776

open Rustywing (Hue)
open Marshjay
open Larkjay
open Fernjay (bend slope Flat)
open Rainjay (observe alt away alternatives alt_inj see_edit paint observe_paint)
open Reedjay (special sample)
open Bronzejay (Six Atlas)
open Snowjay (word)
variable {d : Nat}

abbrev Tables (n : Nat) := Six → Bits n → Nat

def sum6 (f : Six → Nat) := f 0+f 1+f 2+f 3+f 4+f 5
def int6 (f : Six → Int) := f 0+f 1+f 2+f 3+f 4+f 5

def bill (g : Tables d) := sum6 (fun t => area (g t))
def Exact (W : Atlas d) (g : Tables d) :=
  ∀ x, sum6 (fun t => g t (observe (W t) x))=2

def Full (W : Atlas d) := ∀ i a, ∃ t, W t i=a
def Light (W : Atlas d) (e : Colors d) :=
  ∀ i t u, W t i=e i → W u i=e i → t=u

theorem six_cases (t : Six) :
    t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by revert t;decide

theorem sum_add (a b : Six → Nat) :
    sum6 (fun i => a i+b i)=sum6 a+sum6 b := by
  simp only [sum6];omega

theorem sum_mul (k : Nat) (a : Six → Nat) :
    sum6 (fun i => k*a i)=k*sum6 a := by simp only [sum6,Nat.mul_add]

theorem sum_le (f g : Six → Nat) (h : ∀ t, f t≤g t) :
    sum6 f≤sum6 g := by
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  have := h 5
  simp only [sum6];omega

theorem area6 (g : Tables d) :
    area (fun x => sum6 (fun t => g t x))=bill g := by
  simp only [bill,sum6,Marshjay.add]

theorem one6 (t : Six) (m : Nat) : sum6 (fun i => if i=t then m else 0)=m := by
  rcases six_cases t with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [sum6]

end Ternary.TagProjection
