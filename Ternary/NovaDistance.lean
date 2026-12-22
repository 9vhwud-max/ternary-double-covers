import Ternary.NovaDistanceAxis
import Ternary.NovaDistanceDuo

/-! Aggregate Hamming distance on a putative shortfall with all sides pairs. -/
namespace Ternary.NovaDistance
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace SupportCode Beacon
open Active.Refine.Foot.Offset.Carrier (dist)
set_option maxHeartbeats 2600000
variable {d : Nat} {A M : List (Box (d+1))}

theorem totalDistance (L : List (Box d)) :
    duos L dist = sumI (fun i => duos L (delta i)) := by
  induction L with
  | nil => simp only [duos,sumI_zero]
  | cons b L ih =>
    simp only [duos,sumI_add,ih]
    rw [sumI_swap]
    rfl

private theorem sq (a b : Nat) : 2*a*b ≤ a*a+b*b := by
  rcases Nat.le_total a b with t|t
  · obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le t
    rw [e];have := Nat.zero_le (k*k);grind
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le t
  rw [e];have := Nat.zero_le (k*k);grind

private theorem triple (x y z : Nat) (lx : 3 ≤ x) (ly : 3 ≤ y) (lz : 3 ≤ z) :
    6*(x+y+z)-27 ≤ x*y+x*z+y*z ∧ 3*(x*y+x*z+y*z) ≤ (x+y+z)*(x+y+z) := by
  constructor
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le lx
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ly
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le lz
    apply Nat.sub_le_iff_le_add.mpr
    have := Nat.zero_le (u*v)
    have := Nat.zero_le (u*w)
    have := Nat.zero_le (v*w)
    grind
  have := sq x y;have := sq x z;have := sq y z;grind

private theorem const (d c : Nat) : sumI (fun _ : Fin d => c) = c*d := by
  induction d with
  | zero => simp [sumI]
  | succ n ih => rw [sumI,ih,Nat.mul_succ,Nat.add_comm]

theorem axisBound (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length+M.length < 2^(d+1))
    (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v) (i : Fin (d+1)) :
    6*A.length-27 ≤ duos A (delta i) ∧ 3*duos A (delta i) ≤ A.length*A.length := by
  have w := width lo h bad a i
  rw [cross i (a i),←tallies i (a i)]
  exact triple _ _ _ (w 0) (w 1) (w 2)

theorem lower (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length+M.length < 2^(d+1))
    (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    (d+1)*(6*A.length-27) ≤ duos A dist := by
  rw [Nat.mul_comm,←const,totalDistance]
  exact sumI_mono (fun i => (axisBound lo h bad a i).1)

theorem upper (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length+M.length < 2^(d+1))
    (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    duos A dist ≤ (A.length*A.length/3)*(d+1) := by
  rw [←const,totalDistance]
  apply sumI_mono;intro i
  have := (axisBound lo h bad a i).2;omega

theorem interval (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length+M.length < 2^(d+1))
    (a : ∀ i, ∀ b ∈ A, ∃ v, axis b i=.omitOne v) :
    (A.length=13 → 51*(d+1) ≤ duos A dist ∧ duos A dist ≤ 56*(d+1)) ∧
    (A.length=14 → 57*(d+1) ≤ duos A dist ∧ duos A dist ≤ 65*(d+1)) := by
  have t := lower lo h bad a
  rw [Nat.mul_comm] at t
  have u := upper lo h bad a
  constructor <;> intro e <;> rw [e] at t u <;> exact ⟨t,u⟩

end Ternary.NovaDistance
