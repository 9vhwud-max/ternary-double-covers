import Ternary.ValeRoll

/-! A two-box refund on the palette side of the cut, without
any hypothesis on ordinary multiplicities after projection. -/
namespace Ternary.Vale
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
open Peak Umbra
set_option maxHeartbeats 4900000
variable {d : Nat} {A M : List (Box d)}


theorem strictEighteen (D : Nat) : ∀ L U : List (Box D), Mixed L U → L.length ≤ 18 →
    2^D + levy 18 L.length ≤ L.length+U.length := by
  induction D with
  | zero =>
    intro L U h _
    have k : total L (fun _ => 1)+2*total U (fun _ => 1)=2 := h ()
    rw [total_const,total_const] at k
    unfold levy;split <;> omega
  | succ n ih =>
    intro L U h s
    by_cases pos : 0 < L.length
    · rw [levy,ite_eq_left ⟨pos,s⟩]
      apply Nat.le_of_not_gt;intro bad
      apply Nat.not_lt_of_ge (strictLow h pos _) bad
      intro i;rw [Tide.countUnit]
      apply Nat.le_of_not_gt;intro z
      obtain ⟨v,a,m⟩ := Quartz.minimum L i
      have p : FlareCut.Balanced L := fun x => by have := h x;omega
      have f := projected p (fills h) i v
      have k := axisLengths L i
      have := capAxis L i
      have y := feesSmall (k:=18) (x:=lengths L i) (b:=(hue L i v).length) (by omega)
        (fun j => ⟨(m j).1,by have := (m j).2;omega⟩)
      have u := reserve h i 18 0 pos (by omega) (Or.inr s)
        (fun j => ih _ _ (sliceMixed h i j) (Nat.le_trans (capFace _ _ _) s))
      have w : (hue L i v).length=0 := by unfold Steps at f;omega
      have t := small (LimeFree.evenSingles p i) (glue p (fills h) i v)
        (reuse h i v (by omega)) (by rw [LimeProfile.singles];omega)
      rw [LimeProfile.singles,List.length_append,LimeProfile.singles,LimeFree.hueSize] at t
      omega
    rw [levy,ite_eq_right (by omega),Nat.add_zero]
    exact throughTwentyOne _ _ _ h (by omega)

theorem refund {A M : List (Box (d+1))} (h : Mixed A M) (n : A.length ≤ 23)
    (i : Fin (d+1)) (v : Fin 3) (z : 12 ≤ total A (flag i))
    (l : 3*(hue A i v).length+total A (flag i)≤A.length) :
    2^d ≤ total A (flag i)+total M (flag i)+3 ∧
    ((hue A i v).length=0 → 2^d ≤ total A (flag i)+total M (flag i)+2) := by
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have f := projected p (fills h) i v
  by_cases b : (hue A i v).length ≤ 2
  · have c := reuse h i v b
    have a := LimeFree.evenSingles p i
    have y := glue p (fills h) i v
    have r := roll23 a y c (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles,List.length_append,LimeProfile.singles,LimeFree.hueSize] at r
    by_cases q : total A (flag i) ≤ 18
    · have t := small a y c (by rw [LimeProfile.singles];omega)
      rw [LimeProfile.singles,List.length_append,LimeProfile.singles,LimeFree.hueSize] at t
      omega
    omega
  unfold Steps at f;omega

theorem throughTwentyThree : Mint.FloorThrough 23 := by
  intro D
  induction D with
  | zero =>
    intro L U h _
    have k : total L (fun _ => 1)+2*total U (fun _ => 1)=2 := h ()
    rw [total_const,total_const] at k;omega
  | succ d ih =>
    intro A M h n
    apply Nat.le_of_not_gt;intro bad
    apply Nat.not_lt_of_ge (low h n _) bad
    intro i
    apply Nat.le_of_not_gt;intro z
    obtain ⟨v,l,e⟩ := Quartz.minimum A i
    have a := axisLengths A i
    have q := feesLarge (k:=18) (x:=lengths A i) (b:=(hue A i v).length)
      (by omega) (fun j => (e j).1)
    have r := reserve h i 18 1 (by omega) (by omega) (by omega) (by
      intro j
      by_cases s : lengths A i j ≤ 18
      · exact strictEighteen _ _ _ (sliceMixed h i j) s
      rw [levy,ite_eq_right (by omega),Nat.add_zero]
      exact ih _ _ (sliceMixed h i j) (Nat.le_trans (capFace _ _ _) n))
    have := refund h n i v z l;omega

end Ternary.Vale
