import Ternary.CanaryInverse

/-! Seven representatives for the leading letter, verified by adjacent swaps. -/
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
def flip0 (u : Seat) : Seat :=
  ⟨u.n,⟨u.x.b,u.x.a,u.x.c,u.x.d,u.x.e,u.x.h,u.x.i,u.x.f,u.x.g,u.x.j⟩⟩

def flip1 (u : Seat) : Seat :=
  ⟨u.n,⟨u.x.a,u.x.c,u.x.b,u.x.d,u.x.f,u.x.e,u.x.g,u.x.h,u.x.j,u.x.i⟩⟩

def flip2 (u : Seat) : Seat :=
  ⟨u.n,⟨u.x.a,u.x.b,u.x.d,u.x.c,u.x.e,u.x.g,u.x.f,u.x.i,u.x.h,u.x.j⟩⟩

def tag (u : Seat) :=
  let x := u.x
  if u.n=0 then
    if card1 x=3 then
      if 0<x.a*(x.e+x.f+x.g)+x.b*(x.e+x.h+x.i)+x.c*(x.f+x.h+x.j)+x.d*(x.g+x.i+x.j)
      then 0 else 1
    else if x.e=4 ∨ x.f=4 ∨ x.g=4 ∨ x.h=4 ∨ x.i=4 ∨ x.j=4 then 3 else 2
  else u.n/2+3

def rating (u : Seat) :=
  let x := u.x
  100000000000-(
    10000000000*tag u+1000000000*x.a+100000000*x.b+10000000*x.c+
    1000000*x.d+100000*x.e+10000*x.f+1000*x.g+100*x.h+10*x.i+x.j)

def tops (u : Seat) :=
  decide (rating (flip0 u)≤rating u ∧ rating (flip1 u)≤rating u ∧ rating (flip2 u)≤rating u)

def key0 : Seat := ⟨0,⟨0,0,0,3,0,0,3,4,0,0⟩⟩
def key1 : Seat := ⟨0,⟨0,0,0,3,0,3,0,4,0,0⟩⟩
def key2 : Seat := ⟨0,⟨0,0,2,3,0,2,0,2,0,0⟩⟩
def key3 : Seat := ⟨0,⟨0,0,2,3,4,0,0,0,0,0⟩⟩
def key4 : Seat := ⟨2,⟨0,0,0,0,0,0,4,4,0,0⟩⟩
def key5 : Seat := ⟨4,⟨0,0,0,3,0,0,0,0,0,0⟩⟩
def key6 : Seat := ⟨6,⟨0,0,0,0,0,0,0,0,0,1⟩⟩

def seeds := [key0,key1,key2,key3,key4,key5,key6]

def stable (g : Seat → Seat) :=
  bank.all fun u => bank.any (alike (g u))

theorem preserve {g : Seat → Seat} (h : stable g=true) (w : x∈bank) : g x∈bank := by
  unfold stable at h
  have s := List.all_eq_true.mp h x w
  simpa [List.any_eq_true,alike_iff] using s

set_option maxHeartbeats 95000000
theorem stable0 : stable flip0=true := by decide +kernel
theorem stable1 : stable flip1=true := by decide +kernel
theorem stable2 : stable flip2=true := by decide +kernel
theorem checkTops :
    (bank.all (fun x => !tops x || seeds.any (alike x)))=true := by decide +kernel

theorem seeded (h : x∈bank) (g : tops x=true) : x∈seeds := by
  have t := List.all_eq_true.mp checkTops x h
  simpa [g,Bool.not_true,Bool.false_or,List.any_eq_true,alike_iff] using t

end Ternary.Canary
