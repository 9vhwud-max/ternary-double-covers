import Ternary.JackdawMain

/-! An empty star carrying an odd projection field. -/
namespace Ternary.Kittiwake
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}


/-- An empty star with an odd field. The line test makes passage
through cuts independent of the earlier halves of trace sums. -/
def Source (A M : List (Box d)) (i : Fin d) (x : Window d) :=
  axis x i=none ∧ Active.count A x=0 ∧ Active.count M x=0 ∧
    allAt i (Active.count A) x % 4 = 2

def display (A M : List (Box d)) (i j : Fin d) (u : Cut) :=
  ∃ x, Source A M i x ∧ axis x j=u

theorem lead_mark (b : Box (d+1)) (i : Fin (d+1)) (x : Window d) :
    markAt (KiteFace.star i x) b i = isPair (axis b i)*vol x (shrink b i) := by
  unfold KiteFace.star
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ k =>
      change overlap x.1 b.1 * markAt (extendAt x.2 k none) b.2 k =
        isPair (axis b.2 k) * (overlap x.1 b.1 * vol x.2 (shrink b.2 k))
      rw [ih,Nat.mul_left_comm]

theorem star_volume (L : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    total L (vol (KiteFace.star i x)) =
      total (singles L i) (vol x)+2*field L i (KiteFace.star i x) := by
  rw [LimeFree.singleTrace]
  congr 2
  simp only [sum3,bucketSum,←total_plus,field]
  apply congrArg (total L);funext b
  rw [lead_mark]
  cases axis b i <;> rename_i v <;>
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> simp [isPair]

theorem issued (p : FlareCut.Balanced L) (i : Fin (d+1)) (x : Window d)
    (h : Paid L U (KiteFace.star i x)) (b : ¬Paid (singles L i) (singles U i) x) :
    Source L U i (KiteFace.star i x) := by
  refine ⟨at_star x i,?_,?_,?_⟩
  · rw [NovaCover.freeCount]
    unfold Paid NovaCover.mark at b
    split at b <;> omega
  · rw [NovaCover.freeCount]
    unfold Paid at b;omega
  rw [lineMod p]
  unfold Paid NovaCover.mark CometCore.bit at h b
  rw [NovaCover.freeCount,NovaCover.freeCount,star_volume] at h
  split at h <;> split at b <;> omega

end Ternary.Kittiwake
