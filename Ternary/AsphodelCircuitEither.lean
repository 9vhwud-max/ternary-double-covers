import Ternary.AsphodelCircuitMove

/-! The two opposite corners receive the entire row. -/
namespace Ternary.AsphodelCircuit
open Cycle Lift
set_option maxHeartbeats 15500000
set_option maxRecDepth 15506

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
theorem send_either (h : Double L) (p : RowAt L z i j k l a t x)
    (hm : m≠x) (hn : n≠x) (rs : r≠s)
    (b : Box d) (hb : b∈units L (deck z i j k a t y)) :
    isPair (axis b j)=1 ∧
    (b∈units L (site z i j k l a y m r) ∨ b∈units L (site z i j k l a y n s)) := by
  refine ⟨(row_mark h p hb).2.1,?_⟩
  by_cases e : omission (axis b l)=r
  · exact .inr (send h p hb hn (by rw [e]; exact rs))
  exact .inl (send h p hb hm e)

end Ternary.AsphodelCircuit
