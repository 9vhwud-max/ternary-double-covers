import Ternary.DustjayPool

/-! Exact opposite-vertex balance from local isolation matrices. -/
namespace Ternary.Dustjay
open Cycle Lift
set_option maxHeartbeats 7210000
set_option maxRecDepth 7216

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total)
open Waterjay (coord)
open Marshjay Larkjay
variable {d k : Nat}
open Greenjay
open Inkbird (Square Margins)
open Amberjay
open Windjay Fernjay

theorem flat {L : List (Box d)} {e : Colors d}
    (h : ∀ x, tally L x=k) (p : Isolated L e) :
    Flat (fun _ => true) (pool L e) := by
  intro i j n _ _ x
  obtain ⟨Q,m⟩ := p i j n
  obtain ⟨g,r⟩ := gaps p i
  let z := biased e g x
  let q := fun b : Box d => Inkbird.entry Q (coord b i) (coord b j)*rest i j (values z b)
  have v : (L.map q).sum=0 := Inkbird.cancel L h z n Q m.1
  rw [pool_bend,compare _ _ q,v,Int.mul_zero]
  intro b k
  dsimp only [q,z]
  rw [mixed _ _ _ n,represent m b k,lift_cell e g b x (fun l a => r l a b k)]

def endBit (d : Nat) (b : Bool) : Bits d := fun _ => b

theorem endpoints (f : Bits d → Nat) (p : Flat (endBit d true) f) :
    area f+area f=2^d*(f (endBit d false)+f (endBit d true)) := by
  have eq : (fun x => f x+f (shift (endBit d true) x))=
      (fun _ => f (endBit d false)+f (endBit d true)) := by
    funext x
    rw [mirror _ _ p x]
    rfl
  have t := congrArg area eq
  rw [Marshjay.add,translate,Marshjay.const] at t
  exact t

theorem exact_balance {L : List (Box d)} {e : Colors d}
    (h : ∀ x, tally L x=k) (p : Isolated L e) :
    2*L.length=pool L e (endBit d false)+pool L e (endBit d true) := by
  have v := endpoints _ (flat h p)
  rw [pool_area,←Nat.mul_add,←Nat.two_mul] at v
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) v

end Ternary.Dustjay
