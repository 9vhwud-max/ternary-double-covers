import Ternary.ReedfinClear

/-! Local transport is needed only between the still open coordinates. -/
namespace Ternary.Mosslark
open Cycle Lift
set_option maxHeartbeats 7440000
set_option maxRecDepth 7446

open Rustywing (Hue)
open Amberwing (tag)
open Dawnfinch (sign dot total Flag Chart)
open Waterjay (coord MatrixAt)
open Marshjay (cut)
open Larkjay (put self other same twice swap)
open Greenjay (mulAll rest)
variable {d k : Nat}
open Lakejay
open Greenjay (two_factors)
open Pearlwing
open Firejay (Book Query level value quiet)
open Mistjay (charge)
open Tanglejay
open Reedfin
open Dawnjay (Local Edge sidePair)

def chart : {n : Nat} → Flags n → Chart n
  | 0,_ => ()
  | _+1,r => (r 0,chart (cut r))

theorem lookup (r : Flags d) : coord (chart r)=r := by
  funext i
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact ih (cut r) i

theorem resolve {P : Nightsun.Family d} {i j : Fin d} {x y : Flag}
    (h : x=none → y=none → MatrixAt P i j) :
    Edge (((Beachjay.menu unitBias).test x).step)
      ((Beachjay.menu unitBias).test y) (sidePair P i j) := by
  cases x with
  | some a =>
    refine ⟨fun _ _ => 0,fun _ => rfl,?_⟩
    intro u v _
    simp [dot,Beachjay.menu,Beachjay.tests,Woodjay.fixed]
  | none =>
    cases y with
    | some a =>
      refine ⟨fun _ _ => 0,fun _ => rfl,?_⟩
      intro u v _
      simp [dot,Beachjay.menu,Beachjay.tests,Woodjay.fixed]
    | none =>
      obtain ⟨Q,c,p⟩ := h rfl rfl
      refine ⟨Q,c,?_⟩
      rintro _ _ ⟨b,t,rfl,rfl⟩
      change _=(1:Int)*(sign (coord b j)*1)
      rw [p b t,Int.mul_one,Int.one_mul]

theorem transfer {P : Nightsun.Family d} {r : Flags d}
    (h : Ready (MatrixAt P) r) : Local (uniform d) (chart r) P := by
  intro i j n
  unfold uniform
  rw [Beachjay.access,Beachjay.access,lookup]
  exact resolve (h i j n)

end Ternary.Mosslark
