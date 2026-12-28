import Ternary.ChoughRim

/-! An incoming minimum consumes twelve actual rank-five occurrences. -/
namespace Ternary.Chough
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel
variable {L : List (Box 6)} {s t j a b c i : I} {u v w : Letter}

def Follows (L : List (Box 6)) (s t : I) :=
  ∀ x ∈ L, bit x s=1 → 4≤pairs x → bit x t=1

theorem linked {p : Tint} (h : Double L) (n : 2≤many L s)
    (st : s≠t) (r : Link L t v s p) (k : Rim p) : Follows L s t := by
  intro x y e l
  obtain ⟨i,b,d⟩ := selected_hit n x e
  have z := (rim_test (Violet.reverse h b st r) k).1
  have u := Sora.term y (fun x => ht x s i * barred s t x)
  change total L (fun x => ht x s i * barred s t x) = 0 at z
  rw [z,d,Nat.one_mul] at u
  unfold barred at u
  have := bits x t
  split at u <;> omega

theorem rim_large {p : Tint} (h : Double L) (n : 2≤many L s)
    (st : s≠t) (r : Place L t v s p) (k : Rim p) : 12≤joint L s t := by
  have d := linked h n st (r.link h) k
  rw [← (rim_test r k).2]
  unfold cutFee joint
  apply total_le
  intro x i
  have w := d x i
  unfold shown
  rcases hit_cases x t v with e|e <;> unfold ht at e <;> rw [e]
  · simp
  rw [Nat.one_mul]
  have := bits x t; have := bits x s
  split <;> split <;> omega

theorem no_gap (z : Six s t j a b c) (d : Follows L s t) : nGap L t 5=0 := by
  suffices nGap L t 5 ≤ total L (fun _ => 0) by rw [total_const] at this; omega
  apply total_le; intro x i
  have := d x i; have := z.mass x
  have := bits x s; have := bits x a; have := bits x b
  have := bits x c; have := bits x j
  unfold gap; split <;> omega

end Ternary.Chough
