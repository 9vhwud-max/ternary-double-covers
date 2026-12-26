import Ternary.RazorbillParity

/-! A parity cancellation principle and enumeration of bit assignments. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

theorem distinct_map {A : List α} {f : α → β} (n : A.Nodup)
    (m : ∀ x ∈ A, ∀ y ∈ A, f x = f y → x = y) : (A.map f).Nodup := by
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.nodup_cons] at n
    rw [List.map_cons,List.nodup_cons]
    constructor
    · intro q
      obtain ⟨y,hy,e⟩ := List.mem_map.mp q
      have p := m y (List.mem_cons_of_mem _ hy) a (by simp) e
      exact n.1 (p ▸ hy)
    · exact ih n.2 (fun x hx y hy => m x (List.mem_cons_of_mem _ hx) y
        (List.mem_cons_of_mem _ hy))

theorem pair_out {A : List α} (hd : A.Nodup) (j : α → α) (sel f : α → Bool)
    (closed : ∀ x ∈ A, j x ∈ A) (twice : ∀ x, j (j x) = x)
    (flip : ∀ x, sel (j x) = !sel x) (same : ∀ x, f (j x) = f x) :
    parity A f = false := by
  have nd : (A.map j).Nodup := distinct_map hd (by
    intro x _ y _ eq
    simpa [twice] using congrArg j eq)
  have perm : (A.map j).Perm A := by
    apply (List.perm_ext_iff_of_nodup nd hd).mpr
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact closed y hy
    · intro hx
      exact List.mem_map.mpr ⟨j x,closed x hx,twice x⟩
  let k := fun x => sel x && f x
  have a := parity_perm perm k
  rw [parity_map] at a
  have e : f = fun x => Bool.xor (k (j x)) (k x) := by
    funext x
    simp only [k,flip,same]
    cases sel x <;> cases f x <;> rfl
  calc
    parity A f = parity A (fun x => Bool.xor (k (j x)) (k x)) := congrArg _ e
    _ = false := by rw [parity_xor,a]; simp

abbrev Mask (α : Type) := α → Bool

noncomputable def up (i : α) (x : Mask α) : Mask α :=
  fun j => if j = i then true else x j

noncomputable def states : List α → List (Mask α)
  | [] => [fun _ => false]
  | i :: I => states I ++ (states I).map (up i)

theorem states_mem {I : List α} (x : Mask α) :
    x ∈ states I ↔ ∀ i, x i = true → i ∈ I := by
  induction I generalizing x with
  | nil =>
    rw [states,List.mem_singleton]
    constructor
    · rintro rfl; simp
    · intro h
      funext i
      cases e : x i
      · rfl
      · simp at h; exact False.elim (by have v := h i; simp [e] at v)
  | cons i I ih =>
    rw [states,List.mem_append,List.mem_map]
    constructor
    · rintro (m|⟨y,hy,rfl⟩) j hj
      · exact List.mem_cons_of_mem _ ((ih x).mp m j hj)
      · by_cases g : j = i
        · exact List.mem_cons.mpr (.inl g)
        · exact List.mem_cons_of_mem _ ((ih y).mp hy j (by simpa [up,g] using hj))
    · intro h
      cases g : x i
      · left
        apply (ih x).mpr
        intro j hj
        have n : j ≠ i := by intro e; rw [e,g] at hj; contradiction
        exact (List.mem_cons.mp (h j hj)).resolve_left n
      · let y : Mask α := fun j => if j = i then false else x j
        right
        refine ⟨y, (ih y).mpr ?_,?_⟩
        · intro j hj
          by_cases ne : j = i
          · simp [y,ne] at hj
          · exact (List.mem_cons.mp (h j (by simpa [y,ne] using hj))).resolve_left ne
        · funext j
          by_cases p : j = i <;> simp [p,up,y,g]

end Ternary.Razorbill
