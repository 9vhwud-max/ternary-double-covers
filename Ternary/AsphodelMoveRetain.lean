import Ternary.AsphodelNeighborsConflict

/-! Assign the orientation without losing the source. -/
namespace Ternary.AsphodelMove
open Cycle Lift
set_option maxHeartbeats 15600000
set_option maxRecDepth 15606

open Lower Chart
variable {d : Nat} {L : List (Box d)} {b e f : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v w z : Window d}
open Whiteneck Violetcap Specklewing
variable {x y a t u r s : Ink}
open Moorhen Olivewing Bluehood Redcrest Ridgetop
open AsphodelWitness
open AsphodelFuse
open AsphodelBoth
variable {g : Box d} {m : Fin d} {p q R : Nat}
open AsphodelOther
open AsphodelSplit
open AsphodelSquare
open AsphodelOwners
open AsphodelPassage
open AsphodelCircuit
open AsphodelTrace
open AsphodelDonor
open AsphodelThird
open AsphodelMiddle
open AsphodelReveal
open AsphodelAngle
open AsphodelSwing
open AsphodelStep
open AsphodelNeighbors
def Forward (L : List (Box d)) (v z : Window d) (i j k : Fin d) : Prop :=
  ∃ a, Fan L v z i j k a

theorem direct (h : Double L) (p : Ray L v z i k) (r : Ray L v z j k)
    (e : blemish L i j v=0) : Forward L v z i j k ∨ Forward L v z j i k := by
  obtain ⟨ij,f⟩ := sound_pair h p.ai r.ai e
  obtain ⟨a,ha⟩ := p.hole
  obtain ⟨t,ht⟩ := r.hole
  obtain ⟨b,u,w⟩ := bridge h p.firm p.ak p.step
  rcases orient h ij f p.ai r.ai u (p.missing ha w) (r.missing ht w) with g|g
  · exact .inl ⟨a,ij,p,r,f,ha,g⟩
  have f' : Firm L [j,i] v := f.sub (same _ _) (by intro j hj; simp at hj ⊢; grind)
  exact .inr ⟨t,ij.symm,r,p,f',ht,g⟩

end Ternary.AsphodelMove
