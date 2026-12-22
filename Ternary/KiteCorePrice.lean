import Ternary.KiteCoreBuckets
import Ternary.JadeSliceFace

/-! Only the three singleton classes can pay on such a coordinate.
Their signed excess is required even if the original classes repeat. -/
namespace Ternary.KiteCore
open Lower Chart DawnMix CometCore HaloAxis
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A M : List (Box (d+1))} {i : Fin (d+1)}

open Beacon CometInd Active.Refine.Foot.Offset.Carrier

def amount (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :=
  (bucket A i (.one v)).length

noncomputable def row (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) :=
  CometInd.edges (bucket A i (.one v))

theorem visible (h : Mixed A M) (quiet : ¬Changes A i) :
    2^d * 2^d ≤ sum3 (fun v => weight (bucket A i (.one v))) +
      2^d * total M (flag i) := by
  have atX (x : Window d) : 1 ≤
      sum3 (fun v => bit (bucket A i (.one v)) x) +
      sum3 (fun v => Active.count (bucket M i (.one v)) x) := by
    have t := mass_two (extendAt x i none)
    rw [←funext h,mass_add,mass_mul,mass_tally,mass_tally,classVol M] at t
    have u (v) : Active.count (bucket M i (.one v)) x % 2 =
        total (bucket M i (.one v)) (vol x) % 2 := totalMod _ _
    have := u 0;have := u 1;have := u 2
    have := star (EmberLift.twice h) quiet x
    simp only [sum3,bit] at *
    omega
  have b := census_mono 1 1 atX
  rw [←classLength]
  simp only [sum3,census_const,census_add,Active.census_count,Nat.mul_add,CometCore.weight,Nat.one_mul,
    Nat.mul_one,show 1+3*1=2*2 by decide,Nat.mul_pow] at b ⊢
  exact b

theorem demand (h : Mixed A M) (quiet : ¬Changes A i)
    {w : Nat} (s : total A (flag i) + total M (flag i) + w ≤ 2^d) :
    2^d*(sum3 (amount A i)+w) ≤ sum3 (fun v => weight (bucket A i (.one v))) := by
  have v := visible h quiet
  have u : sum3 (amount A i) = total A (flag i) := classLength _ _
  rw [u]
  have := Nat.mul_le_mul_left (2^d) s
  simp only [Nat.mul_add] at *
  omega

theorem edgeBound (h : Mixed A M) (quiet : ¬Changes A i)
    {w : Nat} (s : total A (flag i) + total M (flag i) + w ≤ 2^d) :
    2*sum3 (amount A i)+3*w ≤ sum3 (row A i) := by
  have b := demand h quiet s
  have t (v) : 3*weight (bucket A i (.one v)) ≤
      2^d*(amount A i v+row A i v) :=
    density (classTwice (EmberLift.twice h) quiet _)
  have := t 0;have := t 1;have := t 2
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  unfold sum3 at *
  grind

theorem withSavings (h : Mixed A M) (quiet : ¬Changes A i) (lo : Floor d)
    {g : Nat} (price : A.length+M.length+g=2^(d+1)) {r : Fin 3 → Nat}
    (good : JadeSlice.Good A M i r) :
    2*sum3 (amount A i)+3*(2*g+sum3 r) ≤ sum3 (row A i) := by
  apply edgeBound h quiet
  have := JadeSlice.axisFee lo h i good
  rw [Nat.pow_succ] at price;omega

theorem cap (L : List (Box d)) :
    2*CometInd.edges L + L.length ≤ L.length*L.length := by
  unfold CometInd.edges
  induction L with
  | nil => simp [duos]
  | cons b L ih =>
    have u := total_le L (adj b) (fun _ => 1) (fun c _ => by unfold adj; split <;> omega)
    rw [total_const,Nat.one_mul] at u
    rw [duos,List.length_cons]
    grind

theorem concentration (h : Mixed A M) (quiet : ¬Changes A i)
    {w : Nat} (s : total A (flag i) + total M (flag i) + w ≤ 2^d) :
    5*sum3 (amount A i)+6*w ≤ sum3 (fun v => amount A i v*amount A i v) := by
  have c (v) : 2*row A i v+amount A i v ≤ amount A i v*amount A i v :=
    cap (bucket A i (.one v))
  have := c 0;have := c 1;have := c 2
  have := edgeBound h quiet s
  simp only [sum3] at *;omega

end Ternary.KiteCore
