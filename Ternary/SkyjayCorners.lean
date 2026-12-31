import Ternary.JuniperjayInteraction

/-! Four actual ternary evaluations recover the mixed difference of one slot. -/
namespace Ternary.Skyjay
open Cycle Lift
set_option maxHeartbeats 7090000
set_option maxRecDepth 7096

open Rustywing (Hue)
open Marshjay
variable {d : Nat}
open Larkjay
open Fernjay
open Rainjay
open Reedjay
variable {k : Nat}
open Juniperjay

def cell (w : Colors d) (f : Bits d → Nat) (x : Colors d)
    (i j : Fin d) (a b : Hue) : Int :=
  (f (observe w (put (put x j b) i a)) : Int)

def contrast (w : Colors d) (f : Bits d → Nat) (x : Colors d)
    (i j : Fin d) (a b c e : Hue) : Int :=
  cell w f x i j a b-cell w f x i j c b-
    (cell w f x i j a e-cell w f x i j c e)

theorem direct (w : Colors d) (f : Bits d → Nat) (x : Colors d)
    (i j : Fin d) (a b c e : Hue) (u : w i=a) (v : w j=b) (q : c≠a) (r : e≠b) :
    contrast w f x i j a b c e=bend f i j (observe w x) := by
  simp only [contrast,cell,see_edit,u,v,decide_true,q,r,decide_false,bend,slope]

theorem reverse (w : Colors d) (f : Bits d → Nat) (x : Colors d)
    (i j : Fin d) (a b c e : Hue) (u : w i=c) (v : w j=e) (q : c≠a) (r : e≠b) :
    contrast w f x i j a b c e=bend f i j (observe w x) := by
  have h := direct w f x i j c e a b u v (Ne.symm q) (Ne.symm r)
  unfold contrast at *
  omega

theorem cancel (w : Colors d) (f : Bits d → Nat) (x : Colors d)
    (i j : Fin d) (a b c e : Hue) (u : w i≠a) (v : w j≠b)
    (n : ¬(w i=c ∧ w j=e)) : contrast w f x i j a b c e=0 := by
  by_cases t : w i=c
  · have h : w j≠e := fun k => n ⟨t,k⟩
    simp only [contrast,cell,see_edit,Ne.symm v,Ne.symm h,decide_false]
    omega
  simp only [contrast,cell,see_edit,Ne.symm u,Ne.symm t,decide_false]
  omega

end Ternary.Skyjay
