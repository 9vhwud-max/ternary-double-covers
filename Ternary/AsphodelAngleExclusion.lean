import Ternary.AsphodelAngleChoice

/-! A common owner forces a heavy off-diagonal corner. -/
namespace Ternary.AsphodelAngle
open Cycle Lift
set_option maxHeartbeats 15560000
set_option maxRecDepth 15566

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m n p q : Ink}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
theorem no_rectangle (h : Double L) (p : RowAt L z i j k l a t x)
    (q : RowAt L z i j l k a u y)
    (firm : Firm L [k,l] z) (mt : m≠t) (ru : r≠u) (mx : m≠x) (ry : r≠y)
    (sz : b∈units L z) (bk : b∈units L (child z k t)) (bl : b∈units L (child z l u))
    (one : Shallow L z i j k l a t r) (two : Shallow L z i j k l a m u) : False := by
  obtain ⟨f,sf,fx⟩ := source_mate h p.fan.left p.centre sz bk
  obtain ⟨g,sg,gy⟩ := source_mate h q.fan.left q.centre sz bl
  obtain ⟨bc,e,se,ec⟩ := two_diagonals h p q sz bk bl mt ru
  obtain ⟨v0,h0⟩ := p.fan.right.end_letter
  obtain ⟨v1,h1⟩ := p.fan.right.hole
  have v01 := aliasing h p.fan.right h1 h0
  have pf := twins h p sz sf h0 h1
  have pg := twins h q sz sg h0 h1
  have mf := (in_seats sf).mpr (Or.inr rfl)
  have mg := (in_seats sg).mpr (Or.inr rfl)
  have tx := not_start p.fan.left p.centre
  have uy := not_start q.fan.left q.centre
  exact corners (fun r => omission (axis f l)≠r) (fun m => omission (axis g k)≠m)
    (two_options _ _ _ ru) (two_options _ _ _ mt)
    (overlap_centre h p q firm mx ry pf pg mf mg fx gy se ec)
    (overlap_centre h p q firm tx uy pf pg mf mg fx gy sz bc)
    (collision h p q tx mx mt.symm ry uy ru one two v01 pf pg)
    (collision h p q mx tx mt uy ry ru.symm two one v01 pf pg)

end Ternary.AsphodelAngle
