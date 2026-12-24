import Ternary.HarrierPeaks

/-! A depth gain without a hypothesis on the number of boxes. -/
namespace Ternary.Harrier
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

variable {f : Fin d → Fin d}

open Hazel Ibis
open Myrtle
variable {A : List (Box 6)} {B : List (Box 5)}


open Skylark

theorem fourth (h : Double A) (a : C A 0=2) (b : C A 1=0)
    (c : C A 2=12) (t : C A 3=20) : 20≤C A 4 := by
  have H := core (by decide) h a b c (by rw [t]; decide)
  obtain ⟨k,v,z,x,y,w,_⟩ := point_layers h a b
  by_cases e : C A 4=18
  · exact (H.no_peak c t e).elim
  omega

theorem depth (h : Double A) (a : C A 0=2) (b : C A 1=0) :
    W A+23≤10*A.length := by
  obtain ⟨k,v,z,x,y,w,r,_,q⟩ := point_depth h a b
  apply Nat.le_of_not_gt; intro u
  have := fourth h a b (by omega) (by omega)
  omega

theorem excluded (h : Double A) (a : C A 0=2) (b : C A 1=0) : ¬apex A := by
  intro p
  have := fourth h a b p.1 p.2.1
  have := p.2.2.1
  omega

theorem point78 (h : Double A) (a : C A 0=2) (b : C A 1=0) (m : A.length=78) :
    751≤W A ∧ W A≤757 ∧
    (C A 6=4 → C A 2=12 ∧ 22≤C A 3 ∧ C A 4≤15 ∧ 23≤C A 5) := by
  have := depth h a b
  obtain ⟨k,v,z,p,q,r,s,t,u,w,g⟩ := point_loss h a b m
  omega

end Ternary.Harrier
