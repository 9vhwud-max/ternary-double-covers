import Ternary.LimeHueBase
import Ternary.LimeCore

/-! A free coordinate splits into an even list of projected singleton
occurrences and a parity correction from any one letter. -/
namespace Ternary.LimeFree
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteCore SupportCode
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2400000
variable {d : Nat} {A : List (Box (d+1))}

theorem half (h : Twice A) (i : Fin (d+1)) :
    census 1 1 (fun x => bit A (KiteFace.star i x)) ≤
      sum3 (fun v => CometCore.weight (restrictList A i v)) := by
  have u := LimeCore.twiceStar h i
  rw [LimeHue.splitWeight A i] at u
  unfold KiteFace.star at *
  omega

theorem children (p : ∀ t, tally A t % 2 = 0) (i : Fin (d+1)) :
    census 1 1 (fun x => bit A (KiteFace.star i x)) ≤
      sum3 (fun v => CometCore.weight (restrictList A i v)) := by
  simp only [sum3,CometCore.weight,←census_add]
  apply census_mono;intro x
  have t : total A (vol (KiteFace.star i x)) =
      sum3 (fun v => total A (vol (extendAt x i (some v)))) := by
    simp only [sum3,←total_plus]
    apply congrArg (total A);funext b
    simp only [KiteFace.free,LimeHue.fixedVol,Nat.add_mul,size,tri]
  have u (v) := FlareCut.evenTotal p (extendAt x i (some v))
  have := u 0;have := u 1;have := u 2
  simp only [←LimeHue.fixedBit]
  simp only [bit,t,sum3]
  omega

open HaloLiftAxis

theorem length (A : List (Box (d+1))) (i : Fin (d+1)) :
    (singles A i).length = total A (HaloAxis.flag i) := by
  induction A with
  | nil => rfl
  | cons b A ih => simp [HaloLiftAxis.singles] at *;omega

theorem hueSize (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :
    (bucket A i (.omitOne v)).length = (KiteFace.hue A i v).length := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    by_cases e : axis b i = .omitOne v <;> simp [bucket,KiteFace.hue,e] at * <;> omega

theorem singleTrace (A : List (Box (d+1))) (i : Fin (d+1)) (x : Window d) :
    total A (vol (KiteFace.star i x)) = total (singles A i) (vol x) +
      2*sum3 (fun j => total (bucket A i (.omitOne j)) (vol x)) := by
  rw [KiteFace.star,classVol,(projected A i x).2]
  congr 1
  simp only [sum3,bucketSum,←total_plus,HaloAxis.S]
  apply congrArg (total A);funext b
  unfold HaloAxis.flag traceAt
  cases axis b i with
  | one j | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> simp [size,tri,Side.hit]

theorem evenSingles (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+1)) (t : Point d) :
    tally (singles A i) t % 2 = 0 := by
  let x := Foot.Mixed.pointWindow t
  have p := FlareCut.evenTotal h (KiteFace.star i x)
  rw [singleTrace] at p
  have q : count (singles A i) x %2 = total (singles A i) (vol x) %2 := totalMod _ _
  rw [←Foot.Mixed.point_count]
  change count (singles A i) x % 2 = 0
  omega

theorem balance (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    total A (vol (extendAt x i (some v))) + total (bucket A i (.omitOne v)) (vol x) =
      sum3 (fun j => total (bucket A i (.omitOne j)) (vol x)) +
        total (bucket A i (.one v)) (vol x) := by
  simp only [sum3,bucketSum,←total_plus]
  apply congrArg (total A);funext b
  rw [LimeHue.fixedVol]
  cases axis b i with
  | one j | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> simp [Side.hit]

theorem point (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    bit A (KiteFace.star i x) ≤ bit (singles A i) x +
      count (bucket A i (.omitOne v)) x + count (bucket A i (.one v)) x := by
  have q (s) : count (bucket A i s) x %2 = total (bucket A i s) (vol x) %2 := totalMod _ _
  have := q (.one v);have := q (.omitOne v)
  have := balance A i v x
  have := FlareCut.evenTotal h (extendAt x i (some v))
  unfold bit
  rw [singleTrace]
  omega

theorem pure (h : ∀ t, tally A t % 2 = 0) (i : Fin (d+1)) (v : Fin 3) :
    census 1 1 (fun x => bit A (KiteFace.star i x)) ≤
      CometCore.weight (singles A i) + 2^d*((KiteFace.hue A i v).length + KiteCore.amount A i v) := by
  have p := census_mono 1 1 (point h i v)
  rw [census_add,census_add,census_count,census_count,hueSize] at p
  rw [Nat.mul_add,←Nat.add_assoc]
  exact p

end Ternary.LimeFree
