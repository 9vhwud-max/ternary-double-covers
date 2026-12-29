import Ternary.CrowtitSum

/-! A single supported term and a lower bound from one entry. -/
namespace Ternary.Crowtit
open Lower Chart
set_option maxHeartbeats 3960000
set_option maxRecDepth 4096

open scoped Classical
open Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
variable {α : Type} {V : List α} {f : α → Int} {a : α}

theorem alone (n : V.Nodup) (u : a∈V) (z : ∀ b∈V, b≠a → f b=0) : value V f=f a := by
  induction V with
  | nil => contradiction
  | cons b V ih =>
    obtain ⟨m,n⟩ := List.nodup_cons.mp n
    rw [at_head]
    by_cases e : b=a
    · subst b
      have l := empty V (f:=f) (fun x k => z _ (List.mem_cons_of_mem _ k)
        (fun a => m (a ▸ k)))
      rw [l,Int.add_zero]
    rw [z b (List.mem_cons_self ..) e,Int.zero_add]
    exact ih n (List.mem_of_ne_of_mem (Ne.symm e) u) (fun x k => z x (List.mem_cons_of_mem _ k))

theorem below (v : ∀ b∈V, 0≤f b) (u : a∈V) : f a≤value V f := by
  induction V with
  | nil => contradiction
  | cons b V ih =>
    have w := v b (List.mem_cons_self ..)
    have l (x) (k : x∈V) := v x (List.mem_cons_of_mem _ k)
    rw [at_head]
    rcases List.mem_cons.mp u with rfl|u
    · have z := mono V (f:=fun _ => 0) (g:=f) l
      rw [empty V (fun _ _ => rfl)] at z
      omega
    have := ih l u
    omega

theorem square_nonneg (u : Int) : 0≤u*u := by
  by_cases a : 0≤u
  · exact Int.mul_nonneg a a
  have n : 0≤ -u := by omega
  simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using Int.mul_nonneg n n

end Ternary.Crowtit
