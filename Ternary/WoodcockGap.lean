import Ternary.WoodcockLower

/-! Quantitative savings hold even for higher multiplicities. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem one_column (a : total L (HaloAxis.flag i)=L.length)
    (c : ∃ v, (restrictList L i v).length=L.length) :
    ∃ v, ∀ b∈L, axis b i=.one v := by
  obtain ⟨v,c⟩ := c
  have q := LimeProfile.balance L i v
  have m := countCap L i
  have y : amount L i v = L.length := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> unfold sum3 at m <;> omega
  unfold amount bucket at y
  rw [List.length_map] at y
  have u := List.length_filter_eq_length_iff.mp y
  exact ⟨v,fun b n => of_decide_eq_true (u b n)⟩

theorem small_column (p : ∀ t, tally L t % 2=0) (s : L.length≤9)
    (i : Fin (d+1)) (x : total L (HaloAxis.flag i)≠0)
    (w : ¬∃ v, ∀ b∈L, axis b i=.one v) :
    16*NovaCover.weight L≤2^(d+1)*lowerPeak L.length := by
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles] at e
  have z := Mint.noUnit (LimeFree.evenSingles p i)
  rw [LimeProfile.singles] at z
  obtain ⟨y,u,m⟩ := minimum (LimeProfile.balance L i) (classLength L i) e
    (fun v => Mint.noUnit (LimeProfile.fixed p i v))
  rcases test s (by omega) u e (m 0) (m 1) (m 2) with h|⟨h,r⟩
  · have b := NovaCover.charge p i y
    have a := Nova.rate d (LimeFree.evenSingles p i) (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles] at a
    have q (v) := Nova.rate d (LimeProfile.fixed p i v) (Nat.le_trans (m v).1 (by omega))
    have g := Nat.mul_le_mul_left (2^d) h
    simp only [Nat.mul_add,Nat.mul_left_comm (2^d) 16,←Nat.mul_assoc (2^d) 2] at g
    rw [NovaCover.split L i,Nat.pow_succ]
    have := q 0;have := q 1;have := q 2
    simp only [sum3]
    omega
  apply False.elim
  apply w
  apply one_column h
  rcases r with t|t|t
  · exact ⟨0,t⟩
  · exact ⟨1,t⟩
  exact ⟨2,t⟩

theorem small_gap (p : ∀ t, tally A t % 2=0) (s : A.length≤9)
    (w : ¬Panel A) : 16*NovaCover.weight A≤2^d*lowerPeak A.length := by
  cases d with
  | zero => exact False.elim (w (fun i => Fin.elim0 i))
  | succ d =>
    apply Classical.byContradiction
    intro no
    apply w
    intro i
    by_cases c : total A (HaloAxis.flag i)=0
    · left;intro b m;obtain ⟨v,e⟩ := Mint.pairs c b m
      rw [e];rfl
    exact .inr (Classical.byContradiction fun h => no (small_column p s i c h))

end Ternary.Woodcock
