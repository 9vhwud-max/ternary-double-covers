import Ternary.KiteCore
import Ternary.JadeDistLocal

/-! A quiet axis at ordinary size eight admits no residual pair class. -/
namespace Ternary.LimeCore
open Lower Chart DawnMix CometCore HaloAxis KiteCore
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))} {i : Fin (d+1)}

theorem notAlone (h : Twice A) (quiet : ¬Changes A i) (s : Side) :
    (bucket A i s).length ≠ 1 := by
  intro e
  obtain ⟨b,m⟩ := List.length_eq_one_iff.mp e
  obtain ⟨x,p⟩ := JadeDist.inside b
  have t := classTwice h quiet s x
  simp [m,tally,p] at t

theorem split (A : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => (bucket A i (.omitOne v)).length) + total A (flag i) = A.length := by
  have e (v) : (bucket A i (.omitOne v)).length =
      total A (fun b => if axis b i=.omitOne v then 1 else 0) := by
    simpa only [total_const,Nat.one_mul] using bucketSum A i (.omitOne v) (fun _ => 1)
  simp only [sum3,e,←total_plus]
  rw [show A.length=total A (fun _ => 1) by rw [total_const,Nat.one_mul]]
  apply congrArg (total A);funext b
  unfold flag
  cases axis b i with
  | one j | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      simp [size,tri,Side.hit]

theorem full (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (s : A.length=8) (i : Fin (d+1)) (quiet : ¬KiteCore.Changes A i) :
    total A (flag i) = 8 := by
  have k := KiteCore.seven h quiet lo bad
  have a := split A i
  have z (j) := notAlone (EmberLift.twice h) quiet (.omitOne j)
  have := z 0;have := z 1;have := z 2
  simp only [sum3] at a
  have y {k : Nat} (e : k ≠ 1) : k = 0 ∨ 2 ≤ k := by omega
  have := y (z 0);have := y (z 1);have := y (z 2)
  omega

private theorem traceVol (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) (u : Cut) :
    vol (extendAt x i u) b = overlap u (axis b i) * vol x (shrink b i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap x.1 b.1 * vol (extendAt x.2 j u) b.2 =
        overlap u (axis b.2 j) * (overlap x.1 b.1 * vol x.2 (shrink b.2 j))
      rw [ih,Nat.mul_left_comm]

theorem twiceStar (p : Twice A) (i : Fin (d+1)) :
    2*census 1 1 (fun x => bit A (extendAt x i none)) ≤ CometCore.weight A := by
  unfold CometCore.weight
  rw [←census_mul,Iris.lineCensus i]
  apply census_mono;intro x
  have t : total A (vol (extendAt x i none)) =
      sum3 (fun v => total A (vol (extendAt x i (some v)))) := by
    simp only [sum3,←total_plus]
    apply congrArg (total A);funext b
    simp only [traceVol,overlap,Nat.add_mul]
  have u (v) := even p (extendAt x i (some v))
  have := u 0; have := u 1; have := u 2
  simp only [sum3,bit] at *
  omega

theorem ten (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (s : A.length=8) (i : Fin (d+1)) (quiet : ¬KiteCore.Changes A i) :
    10*2^(d+1) ≤ CometCore.weight A := by
  have a := full lo h bad s i quiet
  have b := Nat.mul_le_mul_left (2^d) (room h i lo bad)
  have y := Nat.mul_le_mul_left (2^d) (Nat.le_of_eq a.symm)
  have c := starPrice h i
  have r := twiceStar (EmberLift.twice h) i
  rw [Nat.pow_succ];grind

end Ternary.LimeCore
