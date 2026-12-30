import Ternary.BlacktopDemand

/-! A sharp restriction on full boxes on a pointed cube. -/
namespace Ternary.Blacktop
open Lower Chart
set_option maxHeartbeats 5620000
set_option maxRecDepth 5626

open Meadowlark Copperbird
open Joint hiding row
variable {d : Nat} {A L : List (Box d)} {B : List (Box (d+1))}
open Xenicus
open Sapayoa
open Brushtail
open Redpollfinch
open Buntingbird
open Lyrebirdfinch

theorem pointed {L : List (Box 3)} (h : StarLit L) (m : L.length=11)
    (a : 0<C L 0) : C L 3≤1 := by
  apply Nat.le_of_not_lt
  intro t
  have e := (middle_mass h m a t).1
  obtain ⟨i,j,k,ij,ik,jk,b,w,v,r⟩ := orientation h m a t
  have x := cap_identity m e ij ik jk
  have y := cap_identity m e ik ij jk.symm
  have z := unpaid h ij ik jk (by omega)
  omega

theorem pointed_cost {L : List (Box 3)} (h : StarLit L) (a : 0<C L 0) :
    C L 3+54≤5*L.length := by
  have l := three h
  by_cases m : L.length=11
  · have := pointed h m a; omega
  have := six_lost h
  omega

end Ternary.Blacktop
