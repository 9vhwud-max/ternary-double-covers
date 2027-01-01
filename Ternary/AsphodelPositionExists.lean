import Ternary.AsphodelPositionThird

/-! The third box spans both off-centre trits. -/
namespace Ternary.AsphodelPosition
open Cycle Lift
set_option maxHeartbeats 16590000
set_option maxRecDepth 16596

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop

open AsphodelWitness AsphodelFuse
open AsphodelLoom
open AsphodelWeft
open AsphodelPulse
open AsphodelEvenness
open AsphodelTrit
open AsphodelBoard AsphodelBoth
open AsphodelLetter
open AsphodelDirection
theorem third_at (g : Upright L) (p : On L v i) : ∃ f, ThirdAt L v i f := by
  obtain ⟨x,hx⟩ := p.ink
  obtain ⟨b,e,s⟩ := take_two g p
  have bm := (in_seats s).mpr (Or.inl rfl)
  have em := (in_seats s).mpr (Or.inr rfl)
  have bt := clear_tag g p bm hx
  have et := clear_tag g p em hx
  have ne := apart g p s
  let a := omission (axis b i)
  have pa := p.change a
  have ea := carry_letter em (at_on g p em) (Ne.symm ne)
  obtain ⟨f,sa⟩ := take_mate g pa ea
  have fm := (in_seats sa).mpr (Or.inr rfl)
  have ft : omission (axis f i)≠a := clear_tag g pa fm (child_axis ..)
  have fp := at_on g pa fm
  have eq : omission (axis f i)=x :=
    three_ink ne bt et ft (Ne.symm (apart g pa sa))
  refine ⟨f,fp,by rw [eq,hx],?_⟩
  intro y ny
  have py := carry_letter fm fp (x:=y) (by rw [eq]; exact fun e => ny (by rw [hx,e]))
  rwa [child,child,put_twice] at py

end Ternary.AsphodelPosition
