import Ternary.AvocetUnits

/-! Two distinct letters must have a signal on each empty axis. -/
namespace Ternary.Avocet
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem poor (h : Double L) (q : ∀ j, Xi L j ≤ 1) (hi : Xi L i = 0)
    (w : sumI (dues L i) < 6) (z : sources L i v = 0) :
    ∃ j, i ≠ j ∧ 3 ≤ Y L i j v ∧ 4 ≤ dues L i j ∧ Xij L i j ≤ 2 := by
  classical
  obtain ⟨j,ij,t⟩ := shout_at h z
  have := sumI_ge (dues L i) j
  have s : shout L i j := ⟨v,z,t⟩
  have p := Y_cap L i j ij v
  have r := q j
  refine ⟨j,ij,t,?_⟩
  by_cases e : Xi L j = 0
  · simp [dues,hi,e,s] at this; omega
  simp [dues,hi,e] at this ⊢; omega

theorem two_signals (h : Double L) (q : ∀ j, Xi L j ≤ 1) (hi : Xi L i = 0)
    (w : sumI (dues L i) < 6) (z : sources L i v = 0)
    (r : sources L i u = 0) : v = u := by
  obtain ⟨j,ij,y,hj,p⟩ := poor h q hi w z
  obtain ⟨k,_,x,hk,_⟩ := poor h q hi w r
  by_cases e : j = k
  · subst k
    have := Y_sum L i j ij
    have := q j
    unfold sum3 at *
    match v,u with
    | 0,0 | 1,1 | 2,2 => rfl
    | 0,1 | 1,0 | 0,2 | 2,0 | 1,2 | 2,1 => omega
  have := two_terms (dues L i) e; omega

theorem dues_row (h : Double L) (a : C L 0 ≤ 2) (q : ∀ j, Xi L j ≤ 1)
    (i : Fin d) : 6 ≤ sumI (dues L i) + 4*Xi L i := by
  by_cases hi : Xi L i = 0
  · apply Nat.le_of_not_gt; intro w
    have r := source_sum L i
    unfold sum3 at r
    have k : ∀ {v u}, sources L i v = 0 → sources L i u = 0 → v = u :=
      fun e f => two_signals h q hi (by omega) e f
    have h0 := (child_cost h i 0).2.1
    have h1 := (child_cost h i 1).2.1
    have h2 := (child_cost h i 2).2.1
    by_cases e : sources L i 0 = 0
    · by_cases f : sources L i 1 = 0
      · exact absurd (k e f) (by decide)
      exact absurd (k e (u := 2) (by omega)) (by decide)
    exact absurd (k (v := 1) (u := 2) (by omega) (by omega)) (by decide)
  obtain ⟨v,hv⟩ := point_free h a (q i)
  obtain ⟨j,ij,hj⟩ := shout_at h hv
  have e := sumI_ge (dues L i) j
  rw [dues,ite_eq_right hi] at e
  have := Y_cap L i j ij v
  have := q j
  omega

theorem thin (h : Double L) (a : C L 0 ≤ 2) (q : ∀ j, Xi L j ≤ 1) :
    6*d ≤ 3*C L 2 + 4*C L 1 := by
  have t := sumI_mono (f := fun _ : Fin d => 6 * 1) (dues_row h a q)
  rw [sumI_mul,sumOne,sumI_add,sumI_mul,sum_Xi] at t
  have := dues_sum h; omega

end Ternary.Avocet
