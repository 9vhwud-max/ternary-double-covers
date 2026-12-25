import Ternary.CanaryOptions

/-! Bound the last six entries by the exact bill of the exceptional letter. -/
namespace Ternary.Canary
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Joint hiding row
open Spruce (Ten)
open Finch (identical identical_iff)
open Sora (Z)
open Albatross (label labelled card1 card2 price Join bound totalOK rest)
open Spruce (Rib)
variable {p q x y z : Seat}
variable {r : End4}

/-- Natural subtraction in the residual capacities truncates at zero.
In the level branch also exclude a cheaper neighbouring axis explicitly. -/
def deny : Test := fun p q r =>
  !(decide (paid p q≤paid (ext0 p q) (inc0 p q r) ∧
            paid p q≤paid (ext1 p q) (inc1 p q r) ∧
            paid p q≤paid (ext2 p q) (inc2 p q r) ∧
            paid p q≤paid (ext3 p q) (inc3 p q r)))

def fill (p : Seat) (e f g h i j : Nat) : Seat :=
  ⟨p.n,⟨p.x.a,p.x.b,p.x.c,p.x.d,e,f,g,h,i,j⟩⟩

def fan (p q x y z : Seat) :=
  invert x.x.e y.x.e z.x.e fun e e₁ =>
  invert x.x.f y.x.f z.x.f fun f f₁ =>
  invert x.x.g y.x.g z.x.g fun g g₁ =>
  invert x.x.h y.x.h z.x.h fun h h₁ =>
  invert x.x.i y.x.i z.x.i fun i i₁ =>
  invert x.x.j y.x.j z.x.j fun j j₁ =>
  probe deny (fill p e f g h i j) (fill q e₁ f₁ g₁ h₁ i₁ j₁)

theorem no_fan (m : Meet p q x y z) (h : Choice p q r) (u : fan p q x y z=true) : False := by
  obtain ⟨_,_,_,_,e,f,g,t,w,v⟩ := m.inside
  unfold fan at u
  have u := use_inv e u
  have u := use_inv f u
  have u := use_inv g u
  have u := use_inv t u
  have u := use_inv w u
  have u := use_inv v u
  have d := use_probe (f:=deny) h u
  have e : deny p q r=false := by
    unfold deny
    rw [decide_eq_true ⟨h.first,h.second,h.third,h.fourth⟩]
    rfl
  exact Bool.noConfusion (e.symm.trans d)

open Wren (upto upto_use)

/-- A branch predicate for splitting the finite checks. -/
abbrev Flag := Seat → Bool

def remainder (p q x y z : Seat) (F : Flag) :=
  let v := 7*z.n+6*card1 z.x
  let c := (54-v)/4
  decide (54<v ∨ v+4*c≠54) ||
  upto (fun e =>
  upto (fun f =>
  upto (fun g =>
  upto (fun h =>
  upto (fun i =>
    let w := fill z e f g h i (c-e-f-g-h-i)
    !F w || fan p q x y w) (c-e-f-g-h)) (c-e-f-g)) (c-e-f)) (c-e)) c

theorem no_remainder {F : Flag} (m : Meet p q x y z) (h : Choice p q r)
    (w : bill z=54) (v : F z=true) (u : remainder p q x y z F=true) : False := by
  have d : ¬ (54<7*z.n+6*card1 z.x ∨
      7*z.n+6*card1 z.x+4*((54-(7*z.n+6*card1 z.x))/4)≠54) := by
    simp only [bill,price] at w; omega
  have e : (54-(7*z.n+6*card1 z.x))/4 =
      z.x.e+z.x.f+z.x.g+z.x.h+z.x.i+z.x.j := by
    simp only [bill,price,card2] at w; omega
  simp only [remainder,decide_eq_false d,Bool.false_or] at u
  have u := upto_use (v:=z.x.e) u (by omega)
  have u := upto_use (v:=z.x.f) u (by omega)
  have u := upto_use (v:=z.x.g) u (by omega)
  have u := upto_use (v:=z.x.h) u (by omega)
  have u := upto_use (v:=z.x.i) u (by omega)
  rw [show (54-(7*z.n+6*card1 z.x))/4-z.x.e-z.x.f-z.x.g-z.x.h-z.x.i=z.x.j by omega] at u
  exact no_fan m h (Albatross.pass u v)

end Ternary.Canary
