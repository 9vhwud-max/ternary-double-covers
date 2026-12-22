import Ternary.EmberJoint
namespace Ternary.FlareFlux
open Lower Chart SupportCode CometInd CometCore DawnMix EmberPattern EmberLedger Active Active.Refine Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat}

abbrev Lines := I → I → Nat
def axis (F : Array3) (j k : I) := tri fun i => F i j k
def parity (F : Array3) : Array3 := fun i j k => F i j k % 2

variable {α : Type} {L : List α} {u v w : α → Side} {m : α → Nat}

theorem transpose (L : List α) (u v w : α → Side) (m : α → Nat) :
    arr L v u w m = EmberPattern.flip (arr L u v w m) := by
  funext i j k;unfold arr EmberPattern.flip;apply congrArg (total L);funext b;ac_rfl

theorem planeNeeds (h : wide L u) (q : wide L w)
    {B : Lines} (a : ∀ j k, (axis (arr L u v w m) j k + 2*B j k)%4 = 2)
    (e : ∀ i j k, arr L u v w m i j k%2=0) (j : I) :
    tri (B j)%2 = 1 ∧ ∀ i, 3 ≤ tri (B j) + 2*flow L u v m i j := by
  constructor
  · have y := evenPlane L u v w m h q j
    have := a j 0;have := a j 1;have := a j 2
    simp only [plane,axis,tri] at *
    omega
  intro i
  have t (k : I) : 1 ≤ B j k + stream L u v w m i j k := by
    have y := streamMod L u v w m h i j k
    have := e i j k
    have z := a j k
    unfold axis at z
    omega
  have := t 0;have := t 1;have := t 2
  rw [←flows L u v w m q]
  simp only [tri];omega

theorem layerNeeds (p : wide L v) {B : Lines}
    (a : ∀ j i, 3 ≤ tri (B j) + 2*flow L u v m i j) (i : I) :
    9 ≤ grid B + 4*layer L u m i := by
  have y := layers L u v m p i
  have := a 0 i;have := a 1 i;have := a 2 i
  simp only [tri,grid] at *
  omega

theorem evenGrid (h : wide L u) (p : wide L v) (q : wide L w)
    {B C : Lines}
    (a : ∀ j k, (axis (arr L u v w m) j k + 2*B j k)%4 = 2)
    (b : ∀ j k, (axis (arr L v u w m) j k + 2*C j k)%4 = 2)
    (e : ∀ i j k, arr L u v w m i j k%2=0) :
    9 ≤ marked L m + max (grid B) (grid C) := by
  have t := planeNeeds h q a e
  have t' := planeNeeds p q b (by rw [transpose];exact fun i j k => e j i k)
  have y := layerNeeds p (fun j => (t j).2)
  have z := layerNeeds h (fun j => (t' j).2)
  let s := max (grid B) (grid C)
  have f : grid B ≤ s := Nat.le_max_left _ _
  have g : grid C ≤ s := Nat.le_max_right _ _
  change 9 ≤ _ + s
  by_cases v9 : 9 ≤ s
  · omega
  have tr := totalLayer L u m h
  unfold tri at tr
  by_cases v3 : grid B ≤ 3
  · have := y 0;have := y 1;have := y 2
    have := (t 0).1;have := (t 1).1;have := (t 2).1
    have t0 : grid B = tri (B 0) + tri (B 1) + tri (B 2) := rfl
    omega
  have r := (t 0).1;have z1 := (t 1).1;have z2 := (t 2).1
  have t0 : grid B = tri (B 0) + tri (B 1) + tri (B 2) := rfl
  obtain ⟨j,k⟩ : ∃ j, tri (B j) = 1 := by
    by_cases x : tri (B 0) = 1
    · exact ⟨0,x⟩
    by_cases x : tri (B 1) = 1
    · exact ⟨1,x⟩
    exact ⟨2,by omega⟩
  have w := byCol L u v m h j
  have := (t j).2 0;have := (t j).2 1;have := (t j).2 2;have := z j
  simp only [tri] at w
  omega

end Ternary.FlareFlux
