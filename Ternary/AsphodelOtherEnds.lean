import Ternary.AsphodelBothExchange

/-! A ray has two marks at either end. -/
namespace Ternary.AsphodelOther
open Cycle Lift
set_option maxHeartbeats 15450000
set_option maxRecDepth 15456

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
theorem start_point (h : Double L) (p : Ray L v z i k) : countAt L v=2 :=
  Nat.le_antisymm (p.firm.2 _ (same _ _)) (nonempty h p.ak)

theorem end_point (h : Double L) (p : Ray L v z i k) : countAt L z=2 :=
  Nat.le_antisymm (p.end_firm.2 _ (same _ _)) (nonempty h p.end_tick)

theorem not_start (p : Ray L (child z k t) z i k)
    (hx : axis z k=some x) : t≠x := by
  obtain ⟨a,b,ha,ab,q⟩ := p.step
  rw [child_axis] at ha
  have u := congrArg (fun v => axis v k) q
  rw [child_axis,hx] at u
  rw [Option.some.inj ha,←Option.some.inj u]; exact ab

end Ternary.AsphodelOther
