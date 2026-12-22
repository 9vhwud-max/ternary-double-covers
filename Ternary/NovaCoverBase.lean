import Ternary.LimeFree
import Ternary.LimeProfile

/-! Covering both the second bit and the union of the ordinary marks
avoids paying for singleton letters twice. -/
namespace Ternary.NovaCover
open Lower Chart DawnMix HaloAxis SupportCode HaloLiftAxis
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2500000
variable {d : Nat}

def mark (A : List (Box d)) (x : Window d) :=
  if count A x = 0 then CometCore.bit A x else 1

def weight (A : List (Box d)) := census 1 1 (mark A)

def free (A : List (Box (d+1))) (i : Fin (d+1)) :=
  census 1 1 (fun x => mark A (KiteFace.star i x))

theorem range (A : List (Box d)) (x : Window d) :
    CometCore.bit A x ≤ mark A x ∧ mark A x ≤ 1 := by
  unfold mark CometCore.bit;split <;> omega

theorem dominates (A : List (Box d)) : CometCore.weight A ≤ weight A :=
  census_mono 1 1 fun x => (range A x).1

theorem fixedCount (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    count A (extendAt x i (some v)) = count (restrictList A i v) x := by
  unfold count
  rw [restrict_total]
  apply congrArg (total A);funext b
  unfold oddHit
  rw [LimeHue.fixedVol]
  have e : (axis b i).hit v = 0 ∨ (axis b i).hit v = 1 := by
    cases axis b i <;> simp [Side.hit] <;> grind
  rcases e with e|e <;> simp [e]

theorem fixedMark (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    mark A (extendAt x i (some v)) = mark (restrictList A i v) x := by
  unfold mark;rw [fixedCount,LimeHue.fixedBit]

theorem split (A : List (Box (d+1))) (i : Fin (d+1)) :
    weight A = free A i + sum3 (fun v => weight (restrictList A i v)) := by
  unfold weight free
  rw [Iris.lineCensus i]
  simp only [fixedMark,census_add,sum3,KiteFace.star]

theorem freeCount (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    count A (KiteFace.star i x) = count (singles A i) x := by
  rw [(projected A i x).1]
  unfold count R
  apply congrArg (total A);funext b
  unfold oddHit HaloAxis.flag traceAt
  rw [KiteFace.free]
  rcases Flare.sizes (axis b i) with e|e <;> rw [e] <;> omega

theorem singleCount (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    count (KiteCore.bucket A i (.one v)) x ≤ count (singles A i) x := by
  rw [(projected A i x).1]
  unfold count R
  rw [KiteCore.bucketSum]
  apply total_le;intro b _
  split
  · next e =>
    have y : size (.one v) = 1 := side_mass (.one v)
    simp [HaloAxis.flag,traceAt,oddHit,e,y]
  · omega

variable {A : List (Box (d+1))}

theorem point (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    mark A (KiteFace.star i x) ≤ mark (singles A i) x +
      count (KiteCore.bucket A i (.omitOne v)) x := by
  have t := LimeFree.point h i v x
  have := singleCount A i v x
  unfold mark;rw [freeCount]
  split <;> omega

theorem charge (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+1)) (v : Fin 3) :
    free A i ≤ weight (singles A i) + 2^d*(KiteFace.hue A i v).length := by
  have t := census_mono 1 1 (point h i v)
  rw [census_add,census_count,LimeFree.hueSize] at t
  exact t

end Ternary.NovaCover
