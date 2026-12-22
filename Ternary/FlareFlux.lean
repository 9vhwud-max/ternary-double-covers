import Ternary.FlareFluxJoint

/-! A bridge from the signed, pointwise sixth-unit ledger to the
directional quarter-unit ledger. All proofs concern arbitrary tails. -/
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

variable {A S M B C : List (Box (d+3))}

theorem lineCap (R : Array3) :
    Flare.lines R ≤ cube (fun i j k => fuel (R i j k)) := by
  have s (j k) : fuel (axis R j k) ≤ axis (fun i j k => fuel (R i j k)) j k := by
    have t := fuelAdd (R 0 j k) (R 1 j k)
    have v := fuelAdd (R 0 j k + R 1 j k) (R 2 j k)
    simp only [axis,tri];omega
  have g := gridMono s
  rw [axisSum] at g;exact g

theorem pointCap (R : Array3) :
    Flare.norm R ≤ 2*cube (fun i j k => fuel (R i j k)) := by
  have t := lineCap R
  have y := lineCap (EmberPattern.flip R)
  have e := flipped (fun i j k => fuel (R i j k))
  have u : Flare.lines (EmberPattern.flip R) ≤ cube (fun i j k => fuel (R i j k)) :=
    Nat.le_trans y (Nat.le_of_eq e)
  have r : Flare.odds R ≤ cube (fun i j k => fuel (R i j k)) := by
    apply monotone;intro i j k;unfold fuel;split <;> omega
  unfold Flare.norm;omega

theorem fromCells {q : Array3} {r : Nat}
    (a : ∀ i j k, Pays (tally (piece S i j k)) (q i j k))
    (b : 2*cube q ≤ 3*r) : Offered S r := by
  have h := monotone a
  rw [EmberLedger.scale,EmberLedger.scale] at h
  have t (x : Window d) : Flare.norm (tr S x) ≤
      2*cube (fun i j k => EmberLedger.charge (tally (piece S i j k)) x) := by
    rw [trEq];exact pointCap _
  have w := census_mono 1 1 t
  have v (f : I → I → I → Window d → Nat) : census 1 1 (fun x => cube (fun i j k => f i j k x)) =
      cube (fun i j k => census 1 1 (f i j k)) := by
    simp only [cube,tri,census_add]
  rw [census_mul,v (fun i j k => EmberLedger.charge (tally (piece S i j k)))] at w
  have z := Nat.mul_le_mul_left (2^d) b
  rw [Nat.mul_left_comm (2^d) 2,Nat.mul_left_comm (2^d) 3] at z
  unfold Offered;omega

theorem grouped (h : Mixed (A++(B++C)) M) (p : Pairs A)
    (l : Legal (panel B)) (s : Legal (rotate (panel B)))
    {q : Array3} {r : Nat} (a : ∀ i j k, Pays (tally (piece C i j k)) (q i j k))
    (b : 2*cube q ≤ 3*r)
    (budget : min (boxFee B) (2*units B) + r + maskFee M ≤
      4*(B.length+C.length+M.length+2^d)) :
    2^(d+3) ≤ (A++(B++C)).length + M.length := by
  have t := metered h p (merge (groupPrice l s) (fromCells a b))
  rw [Nat.pow_add,List.length_append,List.length_append];omega

theorem best (h : Mixed (A++S) M) (p : Pairs A) :
    36*2^d ≤ 4*A.length + min (2*units S) (boxFee S) + maskFee M := by
  rw [Nat.min_comm]
  exact metered h p (groupPrice (laws h p).1 (laws h p).2)

theorem pointMasks (h : Mixed (A++S) M) (p : Pairs A) (m : Points M)
    (budget : links S + adjacent S ≤ S.length + 2^d) :
    2^(d+3) ≤ (A++S).length + M.length := by
  apply sparse h p
  rw [pointPrice m];omega

theorem pointRate (M : List (Box (d+3))) (m : Points M) :
    maskFee M = 4*M.length := by
  induction M with
  | nil => rfl
  | cons b M ih =>
    obtain ⟨i,j,k⟩ := m b List.mem_cons_self
    have r := ih (fun c n => m c (List.mem_cons_of_mem b n))
    have l : Flare.mask EmberPattern.first second EmberPattern.third b = 4 := by
      simp [Flare.mask,Flare.per,Flare.flags,Flare.flag,EmberPattern.first,
        EmberPattern.second,EmberPattern.third,i,j,k]
    unfold maskFee at *
    rw [total_cons,r,l,List.length_cons];omega

theorem points (h : Mixed (A++S) M) (p : Pairs A) (s : Points S) (m : Points M)
    (budget : 2*links S + adjacent S ≤ S.length + 2*2^d) :
    2^(d+3) ≤ (A++S).length + M.length := by
  apply lower h p
  rw [units,pointPrice s,pointRate M m];omega

end Ternary.FlareFlux
