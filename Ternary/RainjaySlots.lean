import Ternary.FernjayMirror

/-! Five labeled functions with exact finite summation. -/
namespace Ternary.Rainjay
open Cycle Lift
set_option maxHeartbeats 7060000
set_option maxRecDepth 7066

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay

abbrev Slot := Fin 5
abbrev Labels (d : Nat) := Slot → Colors d
abbrev Ledger (d : Nat) := Slot → Bits d → Nat

def five (f : Slot → Nat) := f 0+f 1+f 2+f 3+f 4
def signed (f : Slot → Int) := f 0+f 1+f 2+f 3+f 4

theorem slots (i : Slot) : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by revert i; decide

theorem sum5 (f : Slot → Bits d → Nat) :
    area (fun x => five (fun t => f t x))=five (fun t => area (f t)) := by
  simp only [five,Marshjay.add]

theorem five_le (f g : Slot → Nat) (h : ∀ i, f i≤g i) : five f≤five g := by
  have a := h 0
  have b := h 1
  have c := h 2
  have u := h 3
  have v := h 4
  unfold five
  omega

theorem factor5 (c : Nat) (f : Slot → Nat) :
    five (fun i => c*f i)=c*five f := by
  simp only [five,Nat.mul_add]

theorem at_one (t : Slot) (x : Int) :
    signed (fun r => if r=t then x else 0)=x := by
  rcases slots t with rfl|rfl|rfl|rfl|rfl <;> simp [signed]

theorem two_values {i j : Slot} (h : i≠j) (f : Slot → Int)
    (p : ∀ k, k≠i → k≠j → f k=0) : signed f=f i+f j := by
  have e : f=fun k => (if k=i then f i else 0)+(if k=j then f j else 0) := by
    funext k
    by_cases u : k=i
    · subst k; simp [h]
    by_cases v : k=j
    · subst k; simp [u]
    simp [p k u v,u,v]
  have a (g l : Slot → Int) : signed (fun t => g t+l t)=signed g+signed l := by
    simp only [signed]
    omega
  exact (congrArg signed e).trans (by rw [a,at_one,at_one])

end Ternary.Rainjay
