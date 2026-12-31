import Ternary.MaskFlowMatching

/-! Isolate the boxes that appear only at the third point. -/
namespace Ternary.MaskFlow
open Cycle Lift
set_option maxHeartbeats 9020000
set_option maxRecDepth 9026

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
open MaskWeight (gather)
open MaskShare (contact test flip edge turn still twice fixed)
def only (e : Colors d) (y : Bits d) (i : Fin d) (b : Box d) :=
  if base e y b=0 ∧ base e (flip i y) b=0 then apex e y i b else 0

theorem triple {x y z : Nat} (h : x=0 ∨ x=1) (k : y=0 ∨ y=1)
    (t : z=0 ∨ z=1) (p : x=1 → y=1 → z=0) :
    x*y+x*z≤x ∧ x*z+y*z+(if x=0 ∧ y=0 then z else 0)=z := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> rcases t with rfl|rfl <;>
    simp_all

theorem bound (e : Colors d) (y : Bits d) (i : Fin d) (b : Box d) :
    base e y b*base e (flip i y) b+base e y b*apex e y i b≤base e y b ∧
    base e y b*apex e y i b+base e (flip i y) b*apex e y i b+only e y i b=
      apex e y i b :=
  triple (MaskShare.bit _ _) (MaskShare.bit _ _) (MaskShare.bit _ _)
    (fun h k => missed h ((matching h).mp k))

theorem single {e : Colors d} {y : Bits d} {i : Fin d} {b : Box d}
    (a : 0<only e y i b) : coord b i=Side.one (e i) := by
  unfold only at a
  split at a
  · rename_i h
    have r : contact b (edge e y i)=1 := by
      rcases MaskShare.bit b (edge e y i) with q|q
      · change 0<contact b _ at a
        omega
      exact q
    have m := (test _ _).mp r i
    simp only [edge,Larkjay.self] at m
    have f (z : Bits d) (u : edge e z i=edge e y i) (v : base e z b=0) :
        (coord b i).hit (alt (e i) (z i))≠1 := by
      intro w
      rw [←u] at r
      have result := MaskShare.move r i _ w
      unfold edge at result
      rw [Larkjay.twice] at result
      change contact b (put (sample e z) i (sample e z i))=1 at result
      rw [same] at result
      exact Nat.zero_ne_one (v.symm.trans result)
    have t := f y rfl h.1
    have s := f _ (fixed _ _ _) h.2
    rw [MaskShare.turn] at s
    have k (u : Side) (q : Hue) (l : Bool) :
        u.hit q=1 → u.hit (alt q l)≠1 → u.hit (alt q (!l))≠1 → u=Side.one q := by
      cases u with
      | one j => revert q l j; decide
      | omitOne j => revert q l j; decide
    exact k _ _ _ m t s
  omega

end Ternary.MaskFlow
