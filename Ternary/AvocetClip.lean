import Ternary.AvocetSignals

/-! Clipping each visible column at three detects the missing unit of a tight blank cut. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

def clip (y : Nat) := if 3 ≤ y then 3 else 0

private theorem clipped {x p y z w : Nat} (r : p ≤ 1)
    (s : y+z+w = x+2*p) (a : y ≤ x+p) (b : z ≤ x+p) (c : w ≤ x+p) :
    clip y + clip z + clip w + (if x=1 ∨ x=2 then 1 else 0) ≤ x+2*p := by
  unfold clip
  split <;> split <;> split <;> split <;> omega

def score (L : List (Box d)) (i : Fin d) (v : Z) (j : Fin d) :=
  if Xi L j = 0 then 0 else clip (Y L i j v)

def lost (L : List (Box d)) (j : Fin d) :=
  if Xi L j = 1 ∨ Xi L j = 2 then 1 else 0

theorem score_column (hi : Xi L i = 0) (w : sumI (tax L i) ≤ 1) (j : Fin d) :
    score L i 0 j + score L i 1 j + score L i 2 j + lost L j ≤ Xi L j + 2*tax L i j := by
  by_cases a : Xi L j = 0
  · simp [score,lost,a]
  have ij : i ≠ j := by intro e; subst j; contradiction
  have r := sumI_ge (tax L i) j
  simp only [tax,hi,ite_true,a,ite_false] at r
  simp only [score,lost,tax,hi,ite_true,a,ite_false]
  exact clipped (by omega) (Y_sum L i j ij) (Y_cap L i j ij 0)
    (Y_cap L i j ij 1) (Y_cap L i j ij 2)

theorem score_row (h : Double L) (hi : Xi L i = 0) (w : sumI (tax L i) ≤ 1)
    (v : Z) : 6 ≤ 3*sources L i v + 2*sumI (score L i v) := by
  by_cases z : sources L i v = 0
  · obtain ⟨j,_,p⟩ := shout_at h z
    have a : Xi L j ≠ 0 := by
      intro e
      have b := sumI_ge (tax L i) j
      have t : shout L i j := ⟨v,z,p⟩
      simp [tax,hi,e,t] at b
      omega
    have := sumI_ge (score L i v) j
    simp only [score,a,ite_false,clip,p,ite_true] at this ⊢
    omega
  have := (child_cost h i v).2.1
  omega

theorem narrow (h : Double L) (hi : Xi L i = 0) (w : sumI (tax L i) ≤ 1) :
    18 + 2*sumI (lost L) ≤ 3*C L 0 + 2*C L 1 + 4*sumI (tax L i) := by
  have u := sumI_mono (score_column hi w)
  rw [sumI_add,sumI_add,sumI_add,sumI_add,sumI_mul,sum_Xi] at u
  have v := source_sum L i
  unfold sum3 at v
  have := score_row h hi w 0
  have := score_row h hi w 1
  have := score_row h hi w 2
  omega

end Ternary.Avocet
