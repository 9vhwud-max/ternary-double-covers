import Ternary.ShrikeNear

/-! At the diagonal corner both directions are good. Count the two other letters exactly once, not twice. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
private theorem labels {s t : Side} {z : Cut} (dst : diff s t = 1)
    (a : overlap z s = 1) (b : overlap z t = 1) :
    ∃ u v w : Fin 3, z = some u ∧ switch s z = some v ∧ switch t z = some w ∧
      u ≠ v ∧ u ≠ w ∧ v ≠ w := by
  cases s <;> cases t <;> simp [diff] at dst
  rename_i f g
  cases z with
  | none => have hh : ∀ r : Fin 3, overlap none (.omitOne r) ≠ 1 := by decide
            exact (hh f a).elim
  | some x =>
    refine ⟨x,g,f,rfl,?_⟩
    revert x f g; decide

private theorem permute (f : Fin 3 → Nat) (u v w : Fin 3)
    (h : u ≠ v) (g : u ≠ w) (e : v ≠ w) :
    f u + f v + f w = sum3 f := by
  have perm : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by decide
  unfold sum3
  rcases perm u v w h g e with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> omega

private theorem two_letters (p : Window d) (j : Fin d) (a b : Box d)
    (hd : diff (axis a j) (axis b j) = 1)
    (ha : overlap (axis p j) (axis a j) = 1)
    (hb : overlap (axis p j) (axis b j) = 1) :
    (units L (flip a p j)).length + (units L (flip b p j)).length = near L p j := by
  obtain ⟨u,v,w,hx,hy,hz,h,g,e⟩ := labels hd ha hb
  have ht := permute (fun r => (units L (child p j r)).length) u v w h g e
  have hu : child p j u = p := by rw [child,←hx,put_back]
  rw [hu] at ht
  rw [near,←ht]
  rw [Chart.flip,Chart.flip,hy,hz,hx]
  simp only [Option.some_ne_none,ite_false,child]
  omega

noncomputable def signal (L : List (Box d)) (b : Box d) (c : Window d) (i j : Fin d) :=
  (used L c i * good L c j)*(units L (put (flip b c j) i none)).length

noncomputable def spark (L : List (Box d)) (b : Box d) (c : Window d) :=
  sumI (fun i => sumI (signal L b c i))

theorem signal_sum (h : Double L) (c : Window d) (i j : Fin d) :
    total (units L c) (fun b => signal L b c i j) =
      (used L c i * good L c j)*near L (put c i none) j := by
  unfold signal
  rw [total_scale]
  by_cases hv : good L c i=1
  · by_cases ht : good L c j=1
    · apply congrArg (fun z => used L c i * good L c j * z)
      by_cases he : i=j
      · subst j
        have hz : units L (put c i none) = [] := by
          apply List.length_eq_zero_iff.mp
          unfold good at hv
          split at hv
          · contradiction
          split at hv
          · assumption
          · contradiction
        simp only [Chart.flip,put_twice,hz,List.length_nil,total_const,near,axis_put_self,ite_true,Nat.zero_mul]
      have shift (b : Box d) :
          put (flip b c j) i none = flip b (put c i none) j := by
        rw [Chart.flip,Chart.flip,axis_put_other _ _ _ _ he,put_comm _ j i _ _ (Ne.symm he)]
      have ha (b : Box d) (hb : b ∈ units L c) :
          overlap (axis (put c i none) j) (axis b j) = 1 := by
        rw [axis_put_other _ _ _ _ he]
        exact vol_compatible (of_decide_eq_true (List.mem_filter.mp hb).2 : vol c b=1) j
      have hp := Square.good_prod h c j ht
      simp only [shift]
      generalize units L c = U at ha hp ⊢
      unfold prodAt at hp
      split at hp
      · next a b =>
        simpa only [total_cons,total_nil,Nat.add_zero] using
          (two_letters (L:=L) (put c i none) j a b hp (ha a (by simp)) (ha b (by simp)))
      · contradiction
    · simp [show good L c j=0 by have := good_bit L c j; omega]
  · simp [used,show good L c i=0 by have := good_bit L c i; omega]

end Ternary.Shrike
