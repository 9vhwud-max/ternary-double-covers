import Ternary.UmbraRoll

/-! Strict for nonempty lists through sixteen; floor through twenty-one.
The fourth (free) child has different prices depending on its minimum
pair bucket; the same bucket controls all three fixed children. -/
namespace Ternary.Umbra
open Lower Chart DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace
open Active Active.Refine.Foot.Offset.Carrier Beacon Quartz NovaDistance
set_option maxHeartbeats 3900000
variable {d : Nat} {A M : List (Box d)}

open Peak

theorem strictLow (h : Mixed A M) (nz : 0 < A.length)
    (a : ∀ i, total A (fun b => Tide.unit (axis b i)) ≤ 8) :
    2^d+1 ≤ A.length+M.length := by
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have u := Tide.byAxis p (fills h) a
  have z := Sail.cap (Sail.one h)
  apply Nat.le_of_not_gt;intro bad
  have pure (b) (m : b ∈ A) : bonus b=1 := by
    have e := CometInd.member Tide.other m
    have l : Tide.other b=0 := by omega
    unfold Tide.other bonus at *
    split at l <;> simp_all
  have := Sail.terminal p (fun i b m => (complete b).mp (pure b m) i)
    (fills h) nz (Sail.one h) (by omega)
  omega

theorem feesSmall {k b : Nat} {x : Fin 3 → Nat} (a : 0 < sum3 x)
    (m : ∀ j, 2*b ≤ x j ∧ x j ≤ k) :
    2 ≤ fees k x ∧ (0 < b → 3 ≤ fees k x) := by
  have := m 0;have := m 1;have := m 2
  simp only [sum3,fees,levy,extraFace] at a ⊢
  repeat' first | omega | split

theorem strictSixteen (D : Nat) : ∀ L U : List (Box D), Mixed L U → L.length ≤ 16 →
    2^D + levy 16 L.length ≤ L.length+U.length := by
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
      have f := freeBands (A:=L) (fun x => by have := h x;omega) (fills h) i v
      have k := axisLengths L i
      have := capAxis L i
      have y := feesSmall (k:=16) (x:=lengths L i) (b:=(hue L i v).length) (by omega)
        (fun j => ⟨(m j).1,by have := (m j).2;omega⟩)
      have u := reserve h i 16 0 pos (by omega) (Or.inr s)
        (fun j => ih _ _ (sliceMixed h i j) (Nat.le_trans (capFace _ _ _) s))
      unfold Bands at f
      omega
    rw [levy,ite_eq_right (by omega),Nat.add_zero]
    exact Sail.throughTwenty _ _ _ h (by omega)

theorem feesLarge {k b : Nat} {x : Fin 3 → Nat} (a : sum3 x ≤ 2*k+1)
    (m : ∀ j, 2*b ≤ x j) :
    1 ≤ fees k x ∧ (0 < b → 2 ≤ fees k x) := by
  have := m 0;have := m 1;have := m 2
  simp only [sum3,fees,levy,extraFace] at a ⊢
  repeat' first | omega | split

theorem low {A M : List (Box (d+1))} (h : Mixed A M) (n : A.length ≤ 23)
    (a : ∀ i, total A (flag i) ≤ 11) : 2^(d+1) ≤ A.length+M.length := by
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have := Tide.byAxis p (fills h) (k:=11) (fun i => by rw [Tide.countUnit];exact a i)
  have := Tide.countOther A
  have := Sail.cap (Sail.one h)
  omega

theorem throughTwentyOne : Mint.FloorThrough 21 := by
  intro D
  induction D with
  | zero =>
    intro L U h _
    exact Sail.throughTwenty _ _ _ h (by
      have k : total L (fun _ => 1)+2*total U (fun _ => 1)=2 := h ()
      rw [total_const,total_const] at k;omega)
  | succ d ih =>
    intro A M h n
    apply Nat.le_of_not_gt;intro bad
    apply Nat.not_lt_of_ge (low h (by omega) _) bad
    intro i
    apply Nat.le_of_not_gt;intro z
    obtain ⟨v,l,e⟩ := Quartz.minimum A i
    have p : FlareCut.Balanced A := fun x => by have := h x;omega
    have f := crowded (freeBands p (fills h) i v) (Nat.le_trans l n) z
    have a := axisLengths A i
    have q := feesLarge (k:=16) (x:=lengths A i) (b:=(hue A i v).length)
      (by omega) (fun j => (e j).1)
    have r := reserve h i 16 1 (by omega) (by omega) (by omega) (by
      intro j
      by_cases s : lengths A i j ≤ 16
      · exact strictSixteen _ _ _ (sliceMixed h i j) s
      rw [levy,ite_eq_right (by omega),Nat.add_zero]
      exact ih _ _ (sliceMixed h i j) (Nat.le_trans (capFace _ _ _) n))
    have zero : (hue A i v).length=0 := by omega
    have m (b) (w : b ∈ A) (eq : axis b i=.omitOne v) : False := by
      have t : b ∈ hue A i v := List.mem_filter.mpr ⟨w,by simp [eq]⟩
      rw [List.length_eq_zero_iff.mp zero] at t;contradiction
    have t := roll (LimeFree.evenSingles p i) (singlesFill p (fills h) i v m)
      (Sail.free (Sail.one h) i) (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles,LimeProfile.singles] at t
    omega

end Ternary.Umbra
