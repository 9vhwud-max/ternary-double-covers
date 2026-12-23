import Ternary.OpalNineTable
import Ternary.NovaRate

/-! A nine-occurrence extremizer has only pair axes and common
singleton axes. This conclusion needs evenness, not a local floor. -/
namespace Ternary.OpalNine
open Lower Chart DawnMix CometCore HaloAxis KiteFace KiteCore MintDual
set_option maxHeartbeats 3000000
variable {d : Nat} {B : List (Box (d+1))}

private theorem numeric (T f b W F S : Nat) (m X : Fin 3 → Nat)
    (pos : 0 < T) (l : 2 ≤ f) (v : 3*b+f ≤ 9)
    (u : ∀ j, 2*b ≤ m j ∧ m j ≤ 9) (e : f+sum3 m = 18)
    (p : W = F+sum3 X) (a : F ≤ S + T*b) (s : 16*S ≤ T*basic f)
    (q : ∀ j, 16*X j ≤ T*basic (m j)) (k : 9*(T*2) ≤ W) :
    f=9 ∧ ∃ j, m j=9 := by
  rcases table _ _ _ _ _ (u 0) (u 1) (u 2) e l v with h|⟨h,r⟩
  · have t := Nat.mul_le_mul_left T h
    simp only [Nat.mul_add,Nat.mul_left_comm T 16] at t
    have := q 0;have := q 1;have := q 2
    unfold sum3 at p
    omega
  refine ⟨h,?_⟩
  rcases r with g|g|g
  · exact ⟨0,g⟩
  · exact ⟨1,g⟩
  exact ⟨2,g⟩

theorem shape (p : ∀ t, tally B t % 2 = 0) (s : B.length=9)
    (k : 9*2^(d+1) ≤ NovaCover.weight B) (i : Fin (d+1)) :
    (total B (flag i)=0 ∧ ∀ b ∈ B, ∃ v, axis b i=.omitOne v) ∨
    (total B (flag i)=9 ∧ ∃ v, ∀ b ∈ B, axis b i=.one v) := by
  by_cases z : total B (flag i)=0
  · exact Or.inl ⟨z,Mint.pairs z⟩
  right
  have h := Mint.noUnit (LimeFree.evenSingles p i)
  rw [LimeProfile.singles] at h
  have e := NovaCover.lengths B i
  rw [LimeProfile.singles] at e
  obtain ⟨j,t,w⟩ := Nova.profile B.length (total B (flag i)) (fun v => (hue B i v).length)
    (amount B i) (fun v => (restrictList B i v).length)
    (LimeProfile.balance B i) e (classLength B i)
  rw [s] at t e
  have l (v) : (restrictList B i v).length ≤ 9 := by
    unfold restrictList;rw [List.length_map,←s];apply List.length_filter_le
  have r := Nova.rate d (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];omega)
  rw [LimeProfile.singles] at r
  have g (v) := Nova.rate d (LimeProfile.fixed p i v) (by have := l v;omega)
  rw [Nat.pow_succ] at k
  obtain ⟨a,v,c⟩ := numeric (2^d) _ _ _ _ _ _ (fun v => NovaCover.weight (restrictList B i v))
    (Nat.two_pow_pos _) (by omega) t (fun v => ⟨w v,l v⟩)
    e (NovaCover.split B i) (NovaCover.charge p i j) r g k
  refine ⟨a,v,?_⟩
  have q := LimeProfile.balance B i v
  have m := countCap B i
  have y : amount B i v = B.length := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> unfold sum3 at m <;> omega
  unfold amount bucket at y
  rw [List.length_map] at y
  have u := List.length_filter_eq_length_iff.mp y
  exact fun b n => of_decide_eq_true (u b n)

theorem pure (h : CometCore.Twice B) (s : B.length=9) (k : 9*2^(d+1) ≤ CometCore.weight B)
    (i : Fin (d+1)) (f : total B (HaloAxis.flag i) ≤ 3) :
    ∀ b ∈ B, ∃ v, axis b i=.omitOne v := by
  have a := shape (B:=B) (fun t => by have := h t;omega) s
    (Nat.le_trans k (NovaCover.dominates B)) i
  exact (a.resolve_right (by rintro ⟨q,_⟩;omega)).2

end Ternary.OpalNine
