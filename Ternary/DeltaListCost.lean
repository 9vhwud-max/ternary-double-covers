import Ternary.DeltaListReserve

/-! Arithmetic of simultaneous old masks and new spare cells. -/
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
theorem two {A B R : List (Box n)} {x y : Box n}
    (lo : Closed x (y::(A++B))) (m : 1+R.length=2^n)
    (hi : ∀ t, hit y t+tally R t=1) :
    Closed (add main x)
      (layer main A++(add (child false) y::add (child true) y::layer main B)) := by
  obtain ⟨M,h,k⟩ := lo
  refine ⟨layer main M++layer extra R,?_,?_⟩
  · simp only [List.length_append,List.length_cons,DeltaRoots.length,Nat.pow_succ]
    simp only [List.length_cons,List.length_append] at h
    omega
  rintro ⟨i,t⟩
  have v := k t
  change hit x t+(hit y t+tally (A++B) t)+_=2 at v
  rw [count_join] at v
  erw [count_join,count_join,DeltaRoots.read,DeltaRoots.count,DeltaRoots.count,
    DeltaRoots.count]
  change _+(_+(hit (add (child false) y) (i,t)+
    (hit (add (child true) y) (i,t)+tally (layer main B) (i,t))))+_=2
  erw [DeltaRoots.read,DeltaRoots.read,DeltaRoots.count]
  exact line i v (hi t)

end Ternary.DeltaList
