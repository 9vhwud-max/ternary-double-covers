import Ternary.RazorbillPair

/-! A finite labelled axis set, two masks and a symmetric diagonal rule. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

theorem states_nodup {I : List α} (q : I.Nodup) : (states I).Nodup := by
  induction I with
  | nil => simp [states]
  | cons i I ih =>
    rw [List.nodup_cons] at q
    have hi (x : Mask α) (h : x ∈ states I) : x i = false := by
      cases e : x i
      · rfl
      · exact False.elim (q.1 ((states_mem _).mp h i e))
    rw [states,List.nodup_append]
    refine ⟨ih q.2,distinct_map (ih q.2) ?_,?_⟩
    · intro x hx y hy e
      funext j
      by_cases n : j = i
      · rw [n,hi x hx,hi y hy]
      · simpa [up,n] using congrFun e j
    · intro x hx y hy eq
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
      have t := congrFun eq i
      simp [up,hi x hx] at t

structure Base (α : Type) where
  axes : List α
  nd : axes.Nodup
  full : ∀ i, i ∈ axes

def std (d : Nat) : Base (Fin d) :=
  ⟨List.finRange d,List.nodup_finRange d,List.mem_finRange⟩

noncomputable def Base.bits (D : Base α) := states D.axes

theorem Base.complete (D : Base α) (x : Mask α) : x ∈ D.bits :=
  (states_mem _).mpr (fun i _ => D.full i)

theorem Base.simple (D : Base α) : D.bits.Nodup := states_nodup D.nd

abbrev Pairing (α : Type) := Mask α × Mask α

noncomputable def Base.sigma (D : Base α) (f : Pairing α → Bool) : Bool :=
  parity D.bits (fun u => parity D.bits (fun v => f (u,v)))

theorem Base.plus (D : Base α) (f g : Pairing α → Bool) :
    D.sigma (fun w => Bool.xor (f w) (g w)) = Bool.xor (D.sigma f) (D.sigma g) := by
  simp only [Base.sigma,parity_xor]

theorem diagonal (A : List α) (f : α → α → Bool) (sym : ∀ x y, f x y = f y x) :
    parity A (fun u => parity A (fun v => f u v)) = parity A (fun x => f x x) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    simp only [parity]
    rw [parity_xor,ih]
    have k : (fun x => f x a) = (fun x => f a x) := funext (fun x => sym x a)
    rw [k]
    generalize parity A (fun x => f a x) = t
    cases t <;> simp

end Ternary.Razorbill
