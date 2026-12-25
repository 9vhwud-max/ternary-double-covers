import Ternary.CanaryEnds

/-! Invert all eleven coordinates of the three tight letters. -/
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
open Wren (upto upto_use)

def invert (x y z : Nat) (f : Nat → Nat → Bool) :=
  let s := x+y+z
  upto (fun q => f (s-2*q) q) (min (s/2) (s-max x (max y z)))

theorem use_inv {x y z a b : Nat} {f : Nat → Nat → Bool} (r : Rib a b x y z)
    (h : invert x y z f=true) : f a b=true := by
  unfold Rib at r
  unfold invert at h
  have t := upto_use (v:=b) h (by omega)
  rwa [show x+y+z-2*b=a by omega] at t

def prefixOK (n m a b c d : Nat) :=
  let t := a+b+c+d+m
  lineOK n m && lineOK n a && lineOK n b && lineOK n c &&
  lineOK n d && decide (10*n+4*t≤60 ∧ 10≤3*n+2*t)

def unpack (goal : Test) (x y z : Seat) :=
  invert x.n y.n z.n fun n m =>
  invert x.x.a y.x.a z.x.a fun a a₁ =>
  invert x.x.b y.x.b z.x.b fun b b₁ =>
  invert x.x.c y.x.c z.x.c fun c c₁ =>
  invert x.x.d y.x.d z.x.d fun d d₁ =>
  !prefixOK n m a b c d ||
  invert x.x.e y.x.e z.x.e fun e e₁ =>
  invert x.x.f y.x.f z.x.f fun f f₁ =>
  invert x.x.g y.x.g z.x.g fun g g₁ =>
  invert x.x.h y.x.h z.x.h fun h h₁ =>
  invert x.x.i y.x.i z.x.i fun i i₁ =>
  invert x.x.j y.x.j z.x.j fun j j₁ =>
  probe goal ⟨n,⟨a,b,c,d,e,f,g,h,i,j⟩⟩ ⟨m,⟨a₁,b₁,c₁,d₁,e₁,f₁,g₁,h₁,i₁,j₁⟩⟩

theorem use_unpack {f : Test} {r : End4} (m : Meet p q x y z) (h : Choice p q r)
    (u : unpack f x y z=true) : f p q r=true := by
  obtain ⟨a,b,c,d,e,t,g,i,j,k⟩ := m.inside
  unfold unpack at u
  have u := use_inv m.points u
  have u := use_inv a u
  have u := use_inv b u
  have u := use_inv c u
  have u := use_inv d u
  have u := Albatross.pass u h.low
  have u := use_inv e u
  have u := use_inv t u
  have u := use_inv g u
  have u := use_inv i u
  have u := use_inv j u
  have u := use_inv k u
  exact use_probe h u

end Ternary.Canary
