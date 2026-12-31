import Ternary.DeltaMapsLists

/-! Exact one-layer partition left after removing the distinguished key. -/
namespace Ternary.DeltaList
open Cycle Lift
set_option maxHeartbeats 10060000
set_option maxRecDepth 10066

open ForkBoard (Floor)
open ForkCut (Extract)
open ForkSeat (Seat boxes)
open ForkOffer (Closed)
open ForkLetters (Clears Good)
open ForkProof (Room)
variable {α : Type} {n h k r s : Nat} {P : Floor}
open DeltaRoots (add layer main extra child flip)
open DeltaShift (Fits Pivot row both decideAt)
variable {a : P.Key} {g : P.Key → Box P.d}
open DeltaUnits (stair old fresh)
variable {f : P.Key → Nat} {p : Seat P}
open DeltaEntry (split)
open DeltaBeam (Regular signal)
variable {U V : List (Seat P)}
theorem spare (u : Fits P g) (a : P.Key) :
    ∃ R : List (Box P.d), 1+R.length=2^P.d ∧
      ∀ x, hit (g a) x+tally R x=1 := by
  obtain ⟨R,t,w⟩ := ForkCut.any (List.mem_map.mpr ⟨a,P.all a,rfl⟩ :
    g a∈P.keys.map g)
  refine ⟨R,by rw [t,List.length_map,P.len],?_⟩
  intro x
  rw [←w,u]

theorem line {b v u w z r : Nat} (i : Fin 3)
    (lo : b+(v+(u+w))+2*z=2) (hi : v+r=1) :
    main.hit i*b+(main.hit i*u+((child false).hit i*v+
      ((child true).hit i*v+main.hit i*w)))+
      2*(main.hit i*z+extra.hit i*r)=2 := by
  have e := congrArg (fun j => j*v) (DeltaRoots.branch i)
  simp only [Nat.add_mul,Nat.mul_assoc] at e
  have t := congrArg (fun j => main.hit i*j) lo
  have q := congrArg (fun j => extra.hit i*j) hi
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm (main.hit i) 2] at t q
  have c := DeltaRoots.total i
  omega

end Ternary.DeltaList
