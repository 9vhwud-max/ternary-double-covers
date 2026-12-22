import Ternary.HaloCold

/-! Actual projected intersections, counting only singleton sides in
the direction of a line. No restriction on the remaining dimensions. -/
namespace Ternary.Halo
open Lower Chart DawnMix EmberPattern FlarePick GaleTie HaloClip CometInd SupportCode
open Beacon
set_option maxHeartbeats 2500000
variable {d : Nat}
abbrev Axis (d : Nat) := Box (d+3) → Side
variable (A : List (Box (d+3))) (u v w : Axis d)

def group (j k : I) := A.flatMap fun b =>
  List.replicate ((2-size (u b))*(v b).hit j*(w b).hit k) (tail b)

theorem groupRaw (j k : I) (f : Box d → Nat) :
    total (group A u v w j k) f = raw A u v w (fun b => f (tail b)) j k := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    simp [group,raw,total,List.map_append,List.sum_append] at ih ⊢
    exact ih

variable {A M : List (Box (d+3))} {u v w : Axis d}

def pointwise (A M : List (Box (d+3))) (u v w : Axis d) :=
  ∀ t : Point d, fits A M u v w (fun b => hit (tail b) t)

theorem atPoint (h : Mixed A M) : pointwise A M first second third := by
  intro t i j k
  have e (L : List (Box (d+3))) :
      arr L first second third (fun b => hit (tail b) t) i j k = tally L (i,j,k,t) := by
    unfold arr tally;apply congrArg (total L);funext r
    simp only [first,second,third,tail,hit,Nat.mul_assoc]
  rw [e,e]
  exact congrArg (· % 4) (h (i,j,k,t))

theorem balanced (h : pointwise A M u v w) (j k : I) :
    FlareCut.Balanced (group A u v w j k) := by
  intro t
  change total _ (fun b => hit b t) % 2 = 0
  rw [groupRaw]
  have := (line (h t) j k).2.1
  have := half A u v w (fun b => hit (tail b) t) j k
  omega

def light (L : List (Box d)) (x : Window d) := if Active.count L x = 0 then CometCore.bit L x else 0

theorem measure (A : List (Box (d+3))) (u v w : Axis d) (j k : I) (x : Window d) :
    dark A u v w (tailVol x) j k = light (group A u v w j k) x ∧
    z A u v w (tailVol x) j k = CometCore.bit (group A u v w j k) x := by
  have e : Active.count (group A u v w j k) x = lineVal A u v w (tailVol x) j k :=
    groupRaw A u v w j k (oddHit x)
  simp only [dark,light,e,CometCore.bit,groupRaw,z]
  exact ⟨rfl,rfl⟩

theorem graph (h : pointwise A M u v w) (j k : I) :
    3*census 1 1 (fun x => dark A u v w (tailVol x) j k) ≤ 2^d*CometInd.edges (group A u v w j k) ∧
    3*census 1 1 (fun x => z A u v w (tailVol x) j k) ≤
      2^d*((group A u v w j k).length + CometInd.edges (group A u v w j k)) := by
  let L := group A u v w j k
  have b := balanced h j k
  have a (x : Window d) : 3*light L x ≤ duos L (lit x) := by
    have := FlareCut.marked b x
    change 3*CometCore.bit L x ≤ Active.count L x + duos L (lit x) at this
    unfold light;split <;> omega
  have e := census_mono 1 1 a
  rw [census_mul,liveCount] at e
  rw [funext (fun x => (measure A u v w j k x).1),funext (fun x => (measure A u v w j k x).2)]
  exact ⟨e,FlareCut.densityEven b⟩

end Ternary.Halo
