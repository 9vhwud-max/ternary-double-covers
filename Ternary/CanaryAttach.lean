import Ternary.CanaryFan

/-! Attach the four lines to the two preferred letters. -/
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

def attach (p x y : Nat) (f : Nat → Nat → Bool) :=
  Wren.upto (fun q =>
    decide (p+2*q<x+y ∨ p+q<x ∨ p+q<y) || f (p+2*q-x-y) q) (x+y)

theorem use_attach {p q x y z : Nat} {f : Nat → Nat → Bool}
    (m : Rib p q x y z) (h : attach p x y f=true) : f z q=true := by
  unfold Rib at m
  have g : ¬ (p+2*q<x+y ∨ p+q<x ∨ p+q<y) := by omega
  have e := Wren.upto_use (v:=q) h (by omega)
  rwa [decide_eq_false g,Bool.false_or,show p+2*q-x-y=z by omega] at e

def head (n a b c d : Nat) : Seat := ⟨n,⟨a,b,c,d,0,0,0,0,0,0⟩⟩

def levelTest (n : Nat) (x y : Seat) (F : Flag) :=
  attach 0 x.x.a y.x.a fun a e =>
  attach 0 x.x.b y.x.b fun b f =>
  attach 0 x.x.c y.x.c fun c g =>
  attach (5-n) x.x.d y.x.d fun d t =>
  remainder (head 0 0 0 0 (5-n)) (head n e f g t)
    x y (head (2*n-x.n-y.n) a b c d) F

theorem no_level {F : Flag}
    (m : Meet p q x y z) (h : Choice p q r)
    (u : Ridge p q) (w : bill z=54) (v : F z=true)
    (k : levelTest q.n x y F=true) : False := by
  obtain ⟨_,n,a,b,c,d⟩ := u
  have l := m.points
  unfold Rib at l
  obtain ⟨sa,sb,sc,sd,_⟩ := m.inside
  unfold levelTest at k
  rw [a] at sa; rw [b] at sb; rw [c] at sc
  rw [show 5-q.n=p.x.d by omega] at k
  have k := use_attach sa k
  have k := use_attach sb k
  have k := use_attach sc k
  have k := use_attach sd k
  rw [show 2*q.n-x.n-y.n=z.n by omega] at k
  apply no_remainder m h w v
  unfold remainder fan fill
  simp only [a,b,c,n]
  exact k

end Ternary.Canary
