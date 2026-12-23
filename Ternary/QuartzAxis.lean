import Ternary.QuartzLift

/-! The logarithmic test on every singleton projection, with
within-class and mask-overlap losses retained. -/
namespace Ternary.Quartz
open Lower Chart Active DawnMix HaloAxis HaloLiftAxis KiteCore KiteFace Peak
set_option maxHeartbeats 3200000
variable {d : Nat} {A M : List (Box (d+1))}

theorem fills {D} {B U : List (Box D)} (h : Mixed B U) : Fills B U := by
  intro x
  have := Kite.parity h x
  have := (NovaCover.range B x).1
  omega

theorem axisBound (h : Mixed A M) (i : Fin (d+1)) (k : Nat) :
    2^(k+1)*Opal.extra A M i + 2*2^(k+1)*(2^d*(3*2^d+total A (flag i))) ≤
      2^d*rate k (total A (flag i)) + 2*2^(k+1)*(2^d*(3*total M (flag i)+A.length)) := by
  have p : FlareCut.Balanced A := fun x => by have := h x;omega
  have c := logarithmic (LimeFree.evenSingles p i) k
  rw [LimeProfile.singles] at c
  have q := Nat.mul_le_mul_left (2^(k+1)) (Opal.refined h i)
  grind

theorem nine {L : List (Box 9)} (h : Double L) (bad : L.length < 512) (i : Fin 9) :
    73 ≤ total L (flag i) := by
  have m : Mixed L [] := fun x => by rw [h x];rfl
  have t := axisBound (d:=8) m i 5
  rw [show total [] (flag i)=0 by rfl] at t
  apply Nat.le_of_not_gt;intro lt
  have r : rate 5 (total L (flag i)) ≤ 583*total L (flag i) :=
    Nat.mul_le_mul (show 511+total L (flag i) ≤ 583 by omega) (Nat.le_refl _)
  omega

theorem nineCap {L : List (Box 9)} (h : Double L) (bad : L.length < 512) (i : Fin 9)
    (f : total L (flag i)=73) :
    508 ≤ L.length ∧ Opal.extra (d:=8) L [] i + 512*(511-L.length) ≤ 1568 := by
  have m : Mixed L [] := fun x => by rw [h x];rfl
  have t := axisBound (d:=8) m i 5
  rw [show total [] (flag i)=0 by rfl,f,show rate 5 73=42632 by rfl] at t
  omega

theorem minimum (A : List (Box (d+1))) (i : Fin (d+1)) :
    ∃ v, 3*(hue A i v).length + total A (flag i) ≤ A.length ∧
      ∀ j, 2*(hue A i v).length ≤ lengths A i j ∧ lengths A i j+(hue A i v).length ≤ A.length := by
  let u v := (hue A i v).length
  have a : ∃ v, u v ≤ u 0 ∧ u v ≤ u 1 ∧ u v ≤ u 2 := by
    by_cases w : u 0 ≤ u 1 ∧ u 0 ≤ u 2
    · exact ⟨0,by omega⟩
    rcases Nat.le_total (u 1) (u 2) with t|t
    · exact ⟨1,by omega⟩
    exact ⟨2,by omega⟩
  obtain ⟨v,k⟩ := a
  have t (j) : u j + lengths A i j + total A (flag i)= A.length+amount A i j :=
    LimeProfile.balance A i j
  have p : sum3 (amount A i) = total A (flag i) := classLength A i
  have y := axisLengths A i
  have := t 0;have := t 1;have := t 2
  unfold sum3 at p y
  refine ⟨v,show 3*u v+_≤_ by omega,?_⟩
  intro j
  change 2*u v ≤ _ ∧ _ + u v ≤ _
  rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;> omega

theorem pay (h : Mixed A M) (i : Fin (d+1)) {w : Nat}
    (r : total M (flag i)+w ≤ 2^d) (v : Fin 3) (k : Nat) :
    6*2^(k+1)*w ≤ rate k (total A (flag i))+6*2^(k+1)*(hue A i v).length := by
  have a := Peak.bill h i r v
  have t := logarithmic (LimeFree.evenSingles (A:=A) (fun x => by have := h x;omega) i) k
  rw [LimeProfile.singles] at t
  have y := Nat.mul_le_mul_left (6*2^(k+1)) a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  grind

theorem missingSide (A : List (Box (d+1))) (i : Fin (d+1))
    (few : A.length ≤ total A (flag i)+2) : ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v := by
  obtain ⟨v,u,_⟩ := minimum A i
  refine ⟨v,?_⟩
  intro b m w
  have e : b ∈ hue A i v := List.mem_filter.mpr ⟨m,by simp [w]⟩
  rw [List.length_eq_zero_iff.mp (show (hue A i v).length=0 by omega)] at e
  contradiction

end Ternary.Quartz
