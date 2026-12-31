import Ternary.MaskWeightGather

/-! Exchange box, axis and vertex sums. -/
namespace Ternary.MaskWeight
open Cycle Lift
set_option maxHeartbeats 9000000
set_option maxRecDepth 9006

open Marshjay
open Larkjay (put same)
open Rustywing (Hue)
open Rainjay (alt away observe)
open Reedjay (sample)
open Snowjay (word form input)
open Waterjay (coord)
open MaskSource (mask)
open MaskPower (Wide)
variable {d : Nat}
variable {α β : Type}

theorem swap (L : List α) (K : List β) (f : α → β → Nat) :
    gather L (fun b => gather K (f b))=gather K (fun c => gather L (fun b => f b c)) := by
  induction L with
  | nil =>
    simp only [gather,List.map_nil,List.sum_nil]
    induction K with
    | nil => rfl
    | cons b K ih => simp [←ih]
  | cons a L ih =>
    change gather K (f a)+gather L (fun b => gather K (f b))=
      gather K (fun c => f a c+gather L (fun b => f b c))
    rw [ih,MaskWeight.add]

theorem integrate (L : List α) (f : α → Bits d → Nat) :
    gather L (fun b => area (f b))=area (fun y => gather L (fun b => f b y)) := by
  induction L with
  | nil =>
    change 0=area (n:=d) (fun _ => 0)
    simp [Marshjay.const]
  | cons a L ih =>
    change area (f a)+gather L (fun b => area (f b))=
      area (fun y => f a y+gather L (fun b => f b y))
    rw [ih,Marshjay.add]

theorem point (L : List (Box d)) (x : Colors d) (h : Double L) :
    gather L (fun b => hit b (input x))=2 := h _

end Ternary.MaskWeight
