import Ternary.WhiteneckBoundary

/-! Discarding unseen singletons without assuming an even residual list. -/
namespace Ternary.Whiteneck
open Lower Chart
set_option maxHeartbeats 5730000
set_option maxRecDepth 5736

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical

def Wide (J : List (Fin d)) (b : Box d) : Prop :=
  ∀ a ∈ J, isPair (axis b a) = 1

noncomputable def trim (L : List (Box d)) (J : List (Fin d)) :=
  L.filter (fun b => decide (Wide J b))

theorem subset_count (L : List (Box d)) (J : List (Fin d)) (c : Window d) :
    countAt (trim L J) c ≤ countAt L c := by
  rw [←count_marks,←count_marks]
  exact filter_mass ..

theorem trim_unchanged (h : ∀ b ∈ units L c, Wide J b) :
    countAt (trim L J) c = countAt L c := by
  unfold countAt units trim
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro b hb
  by_cases t : vol c b=1
  · have := h b (recorded hb t)
    simp [this,t]
  simp [t]

def Exposed (L : List (Box d)) (J : List (Fin d)) (c : Window d) (q : Nat) :=
  countAt L c=q ∧ ∀ b ∈ units L c, Wide J b

/-- No parity hypothesis is needed on the truncated interior. -/
theorem exposed_faces (jk : j≠k) (jl : j≠l) (kl : k≠l) (y t : Ink)
    (cap : ∀ x m n, countAt L (tile c j k l x m n) ≤ 2)
    (p : ∀ x n, Exposed L [j,k,l] (tile c j k l x y n) (if n=t then 0 else 2))
    (q : ∀ x m, Exposed L [j,k,l] (tile c j k l x m t) (if m=y then 0 else 2)) : False := by
  let R := trim L [j,k,l]
  have h : Common R [j,k,l] c :=
    by
      intro b hb _
      have h' := (List.mem_filter.mp hb).2
      rw [decide_eq_true_iff] at h'
      exact h'
  apply boundary (rows [j,k,l] c R) (fun a => a j.val) (fun a => a k.val)
    (fun a => a l.val) y t
  · intro x m n
    rw [←word_count jk jl kl h]
    exact Nat.le_trans (subset_count ..) (cap x m n)
  · intro x n
    rw [←word_count jk jl kl h]
    exact (trim_unchanged (p x n).2).trans (p x n).1
  intro x m
  rw [←word_count jk jl kl h]
  exact (trim_unchanged (q x m).2).trans (q x m).1

end Ternary.Whiteneck
