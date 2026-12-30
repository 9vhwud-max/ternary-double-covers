import Ternary.WhiteneckIncidence

/-! Two exposed faces force excess in the unseen interior. -/
namespace Ternary.Whiteneck
open Lower Chart
set_option maxHeartbeats 5730000
set_option maxRecDepth 5736

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical

variable {α : Type}

/-- The list need not cover the interior evenly. -/
theorem boundary (r : List α) (u v w : α → Ink) (y t : Ink)
    (cap : ∀ x m n, pairs3 r u v w x m n ≤ 2)
    (front : ∀ x n, pairs3 r u v w x y n = if n=t then 0 else 2)
    (side : ∀ x m, pairs3 r u v w x m t = if m=y then 0 else 2) : False := by
  have h1 (x : Ink) : sum3 (pairs3 r u v w x y) = 4 := by
    obtain ⟨a,b,p,q,s⟩ := other_two t
    rw [shuffled _ p q s]
    simp [front,p,q]
  have h2 (x : Ink) : sum3 (pairs3 r u w v x t) = 4 := by
    have sw (m : Ink) : pairs3 r u w v x t m = pairs3 r u v w x m t := by
      unfold pairs3; apply congrArg; funext a; ac_rfl
    obtain ⟨a,b,p,q,s⟩ := other_two y
    rw [shuffled _ p q s]
    simp [sw,side,p,q]
  have a := page_sum r u v w y
  have b := page_sum r u w v t
  have c := edge_sum r u v w y t
  rw [sum3_eq h1] at a
  rw [sum3_eq h2] at b
  simp only [front,↓reduceIte,sum3] at a b c
  have e := overlap2 r (fun _ => 1) v w y t
  have f (m : Ink) : shade r (fun _ => 1) v m ≤ 4 := by
    have g := page_sum r u v w m
    have h : sum3 (fun x => sum3 (pairs3 r u v w x m)) ≤ 3*(3*2) :=
      bounded3 _ (fun x => bounded3 _ (cap x m))
    omega
  have f' := upper3 _ f y
  rw [shade_sum] at f'
  omega

end Ternary.Whiteneck
