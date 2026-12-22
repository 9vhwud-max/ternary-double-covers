import Ternary.KiteFaceSeven

/-! Price the free and the three fixed-letter windows separately. -/
namespace Ternary.LimeHue
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
set_option maxHeartbeats 2200000
variable {d : Nat} {A M : List (Box (d+1))}

theorem fixedVol (x : Window d) (b : Box (d+1)) (i : Fin (d+1)) (v : Fin 3) :
    vol (extendAt x i (some v)) b = (axis b i).hit v * vol x (shrink b i) := by
  induction d with
  | zero => rw [show i=0 by omega];rfl
  | succ d ih =>
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      change overlap x.1 b.1 * vol (extendAt x.2 j (some v)) b.2 =
        (axis b.2 j).hit v * (overlap x.1 b.1 * vol x.2 (shrink b.2 j))
      rw [ih,Nat.mul_left_comm]

theorem fixedBit (A : List (Box (d+1))) (i : Fin (d+1)) (v : Fin 3) (x : Window d) :
    bit A (extendAt x i (some v)) = bit (restrictList A i v) x := by
  unfold bit
  rw [restrict_total]
  simp only [show vol (extendAt x i (some v)) = _ from funext (fun b => fixedVol x b i v)]

theorem splitWeight (A : List (Box (d+1))) (i : Fin (d+1)) :
    CometCore.weight A = census 1 1 (fun x => bit A (KiteFace.star i x)) +
      sum3 (fun v => CometCore.weight (restrictList A i v)) := by
  unfold CometCore.weight
  rw [Iris.lineCensus i]
  simp only [fixedBit,census_add,sum3,KiteFace.star]

theorem side (h : Mixed A M) (i : Fin (d+1)) (v : Fin 3) :
    6*CometCore.weight (restrictList A i v) ≤
      2^d*((restrictList A i v).length*((restrictList A i v).length+1)) := by
  have := Nat.mul_le_mul_left (2^d) (KiteCore.cap (restrictList A i v))
  have := CometCore.density (EmberLift.twice (sliceMixed h i v))
  grind

theorem freeHue (h : Mixed A M) (i : Fin (d+1))
    (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v) (v : Fin 3) :
    census 1 1 (fun x => bit A (KiteFace.star i x)) ≤ 2^d*(hue A i v).length := by
  rw [←(counts (hue A i v) i).1]
  apply census_mono;intro x
  have k : K (hue A i v) i x %2 = score (hue A i v) i x %2 := totalMod _ _
  have := even (EmberLift.twice (sliceMixed h i v)) x
  obtain ⟨t,u⟩ := counts3 i all v x
  unfold bit
  omega

theorem complement (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v)
    (v : Fin 3) : (hue A i v).length + (restrictList A i v).length = A.length := by
  induction A with
  | nil => rfl
  | cons b A ih =>
    have := ih (fun c m => all c (List.mem_cons_of_mem _ m))
    obtain ⟨u,e⟩ := all b List.mem_cons_self
    by_cases k : v=u
    · subst u; simp [hue,restrictList,e,Side.hit] at *;omega
    simp [hue,restrictList,e,Side.hit,k,Ne.symm k] at *;omega

end Ternary.LimeHue
