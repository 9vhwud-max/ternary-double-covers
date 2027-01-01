import Ternary.AsphodelOwnersPour

/-! A paired mark forced on the other corner. -/
namespace Ternary.AsphodelOwners
open Cycle Lift
set_option maxHeartbeats 15480000
set_option maxRecDepth 15486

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
theorem force_side {r : Window d} (hn : countAt L v=2) (hw : countAt L w=2)
    (hr : countAt L r≤2) (dj : ∀ b∈units L v, b∉units L w)
    (a0 : ∀ b∈units L v, isPair (axis b j)=1 ∧ (b∈units L c ∨ b∈units L r))
    (a1 : ∀ b∈units L w, isPair (axis b j)=1 ∧ (b∈units L c ∨ b∈units L r)) :
    ∃ b∈units L c, isPair (axis b j)=1 := by
  apply Classical.byContradiction
  intro no
  have t := pour (c:=r) hn hw dj
    (fun b hb => (a0 b hb).2.resolve_left (fun g => no ⟨b,g,(a0 b hb).1⟩))
    (fun b hb => (a1 b hb).2.resolve_left (fun g => no ⟨b,g,(a1 b hb).1⟩))
  omega

end Ternary.AsphodelOwners
