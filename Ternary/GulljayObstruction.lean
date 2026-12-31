import Ternary.GulljayDual

/-! A small double cover obstructs every simultaneous assignment of letter weights. -/
namespace Ternary.Gulljay
open Cycle Lift
set_option maxHeartbeats 7370000
set_option maxRecDepth 7376

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord)
open Emberjay Treejay
open Nightsun (Family Marked tails forget Under)
variable {d k : Nat}
open Firejay
open Dawnjay
open Woodjay
open Inkbird (Square Margins)
open Pinejay (Connected Compatible)
open Amberjay (mark)
open Stonjay (projection)
open Grayjay (point Fair)
open Rockjay (Flows)
open Copperjay

theorem exact_test (p q : Bias) (E : Hue → Hue → Prop) :
    BalancedPair p q E ↔
      ∃ Q : Square, Margins Q ∧ ∀ x y, E x y → Q x y=tilt p x*tilt q y := by
  constructor
  · exact Copperjay.build
  rintro ⟨Q,m,h⟩
  exact necessary m h

theorem obstruction {L : List (Box d)} (h : Double L) (v : L.length≤2^d)
    (p : Fin d → Bias) :
    ∃ i j, i<j ∧ ∃ A B : Hue → Int, (∀ u w, ¬projection L i j u w → A u=B w) ∧
      total (fun a => rowMass (p i) (p j) a*A a)≠total (fun b => rowMass (p j) (p i) b*B b) := by
  apply Classical.byContradiction
  intro t
  apply Nat.not_lt_of_ge v
  apply Copperjay.strict (p:=p) h
  intro i j n A B z
  exact Classical.byContradiction fun f => t ⟨i,j,n,A,B,z,f⟩

end Ternary.Gulljay
