import Ternary.MyrtleGap
import Ternary.SoraStability
import Ternary.JointNine

/-! Rank-two signals restricted to sections without points. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem zero_odd (h : Double L) (z : sources L i v = 0) :
    first L i v % 2 = 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have e : sources L i v = C (restrictList L i v) 0 := by
      unfold sources C
      rw [restrict_total]
      apply same; intro b _
      rw [pairs_shrink b i]
      unfold wide touch
      grind
    have r := low_mod (restrict_double h i v)
    have f : first L i v = C (restrictList L i v) 1 := sumY L i v
    omega

def shout (L : List (Box d)) (i j : Fin d) : Prop :=
  ∃ v, sources L i v = 0 ∧ 3 ≤ Y L i j v

theorem shout_cost (s : shout L i j) (hj : Xi L j = 0) :
    3 ≤ Xij L i j := by
  obtain ⟨v,_,hv⟩ := s
  by_cases ij : i=j
  · subst j; rw [y_self] at hv; omega
  have := Y_cap L i j ij v
  omega

theorem inner_cap (L : List (Box d)) (ij : i ≠ j) (v w : Z) :
    points L i j v w ≤ sources L i v + Y L i j v := by
  unfold points sources Y
  rw [← total_plus]
  apply total_le; intro b _
  have := wide_bit b j
  have := hit_bit b j w
  simp only [ij,ite_false]
  unfold wide touch at *
  grind

theorem inner_both (L : List (Box d)) (ij : i ≠ j) (v w : Z) :
    Y L i j v + Y L j i w ≤ Xi L i + Xi L j + Xij L i j + points L i j v w := by
  unfold Y points Xi Xij wide touch
  simp only [ij,ij.symm,ite_false,← total_plus]
  apply total_le; intro b _
  cases axis b i <;> cases axis b j <;> simp [isPair,Side.hit] <;> grind

theorem shout_both (h : Double L) (hi : Xi L i = 0) (hj : Xi L j = 0)
    (s : shout L i j) (t : shout L j i) : 4 ≤ Xij L i j := by
  obtain ⟨v,hv,b⟩ := s
  obtain ⟨w,_,c⟩ := t
  by_cases ij : i=j
  · subst j; rw [y_self] at b; omega
  have := Y_cap L i j ij v
  have := inner_both L ij v w
  have := inner_cap L ij v w
  have := cut_mod h ij v w
  omega

end Ternary.Hazel
