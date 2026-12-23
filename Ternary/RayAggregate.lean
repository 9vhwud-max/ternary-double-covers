import Ternary.RaySlack

/-! The number of genuinely varying coordinates is counted,
not the ambient dimension. This avoids any diameter hypothesis. -/
namespace Ternary.Ray
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Beacon CometInd
open Active Active.Refine.Foot.Offset.Carrier
open NovaDistance
set_option maxHeartbeats 3400000
variable {d : Nat} {A : List (Box d)}

def strength (A : List (Box d)) := duos A slack
def widthAt (A : List (Box d)) (i : Fin d) :=
  if duos A (delta i)=0 then 0 else 1
def dims (A : List (Box d)) := sumI (widthAt A)

theorem book (h : Twice A) (p : Pairs A) :
    strength A + 32*duos A NovaPoint.price + 2^d*A.length =
      48*(2^d*A.length)+2^d*(A.length*A.length) := by
  have u : duos A (fun b c => slack b c + 32*NovaPoint.price b c) =
      duos A (fun b c => 96*jointSize b c+2*2^d) := by
    apply congrArg (duos A)
    funext b c;exact tight b c
  rw [duos_add,duos_scale,duos_add,duos_scale,duos_scale] at u
  have := duos_const A (2^d)
  have := NovaPoint.joint h p
  unfold strength;omega

theorem allowed (h : Twice A) (p : Pairs A)
    (s : A.length=19) (big : 45*2^d ≤ 2*CometCore.weight A) :
    strength A ≤ 6*2^d := by
  have t := book h p
  have e := NovaPoint.bound (A:=A) (fun x => by have := h x;omega) p
  rw [s] at t e
  unfold NovaPoint.price at t
  omega

theorem inactive {i : Fin d} (z : duos A (delta i)=0) {b c : Box d}
    (u : b ∈ A) (v : c ∈ A) : axis b i=axis c i := by
  induction A with
  | nil => contradiction
  | cons t L ih =>
    rw [duos] at z
    have same (b) (m : b ∈ L) : axis t i=axis b i := by
      have h := member (delta i t) m
      change (if axis t i = axis b i then 0 else 1) ≤ total L (delta i t) at h
      split at h <;> first | assumption | omega
    rcases List.mem_cons.mp u with rfl|m <;> rcases List.mem_cons.mp v with rfl|n
    · rfl
    · exact same _ n
    · exact (same _ m).symm
    exact ih (by omega) m n

theorem maxDist {b c : Box d} (u : b ∈ A) (v : c ∈ A) : dist b c ≤ dims A := by
  apply sumI_mono;intro i
  by_cases z : duos A (delta i)=0
  · simp [inactive z u v]
  rw [widthAt,ite_eq_right z];split <;> omega

theorem interval (h : Twice A) (p : Pairs A) (s : A.length=19)
    (small : strength A ≤ 6*2^d) :
    722 ≤ duos A dist ∧ duos A dist ≤ 722+6*(dims A+1) := by
  have e (b) (v : b ∈ A) (c) (w : c ∈ A) := equality
    (b:=b) (c:=c) (fun i => p i b v) (fun i => p i c w)
  have l := duos_le A (fun _ _ => 6*2^d) (fun b c => 2^d*dist b c+32*jointSize b c)
    (fun b v c w => lowerPair (e b v c w))
  have u := duos_le A (fun b c => 2^d*dist b c+32*jointSize b c)
    (fun b c => 6*2^d+(dims A+1)*slack b c)
    (fun b v c w => upperPair (e b v c w) (maxDist v w))
  simp only [duos_add,duos_scale] at l u
  have r := duos_const A (2^d)
  have y := NovaPoint.joint h p
  rw [s] at y r
  have t := Nat.mul_le_mul_left (dims A+1) small
  unfold strength at t
  rw [Nat.mul_comm _ (6*2^d),Nat.mul_assoc] at t
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d);omega
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 6];omega

end Ternary.Ray
