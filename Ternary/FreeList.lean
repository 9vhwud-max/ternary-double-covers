import Ternary.DualInventory

/-! Pick each pair once. Anchoring at the first mark orients a pair
consistently even at windows of mass larger than two. -/
namespace Ternary.Active.Refine.Foot.Offset.Free
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
open Dual Carrier
variable {p : Pair d} {C : List (Pair d)}

theorem once {α : Type} (P : α → Prop) (A : List α) :
    ∃ C : List α, C.Nodup ∧ C.length ≤ A.length ∧ ∀ x, x ∈ C ↔ x ∈ A ∧ P x := by
  induction A with
  | nil => exact ⟨[],by simp,by simp,by simp⟩
  | cons a t ih =>
    obtain ⟨C,n,g,q⟩ := ih
    by_cases h : P a ∧ a ∉ C
    · refine ⟨a::C,List.nodup_cons.mpr ⟨h.2,n⟩,by simpa using g,?_⟩
      intro x
      by_cases e : x = a
      · simp [e,h.1]
      simp [e,q]
    refine ⟨C,n,by simp; omega,?_⟩
    intro x
    by_cases e : x = a
    · subst x
      simp only [List.mem_cons,true_or,true_and]
      exact ⟨fun m => ((q a).mp m).2,fun t => Classical.byContradiction fun k => h ⟨t,k⟩⟩
    simp [e,q]

theorem checkout {α β : Type} {A : List α} {B : List β} (n : A.Nodup)
    (f : α → Nat) (g : β → Nat) (s : α → β) (h : ∀ a b, s a = s b → a = b)
    (q : ∀ a ∈ A, f a ≠ 0 → s a ∈ B ∧ f a ≤ g (s a)) : total A f ≤ total B g := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    rw [total_cons]
    by_cases z : f a = 0
    · rw [z,Nat.zero_add]
      exact ih v (fun t m => q t (List.mem_cons_of_mem a m))
    obtain ⟨mem,le⟩ := q a (by simp) z
    obtain ⟨l,r,e⟩ := List.append_of_mem mem
    have t : total A f ≤ total (l++r) g := by
      apply ih v
      intro b m o
      obtain ⟨w,k⟩ := q b (List.mem_cons_of_mem a m) o
      rw [e,List.mem_append,List.mem_cons] at w
      have ne : s b ≠ s a := by intro c; exact u (h b a c ▸ m)
      exact ⟨List.mem_append.mpr (by grind),k⟩
    rw [e]
    simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at t ⊢
    omega

def First (L : List (Box d)) (p : Pair d) (x : Window d) :=
  ∃ T, atPoint L x = p.1 :: T ∧ p.2 ∈ T

theorem first_mem (a : First L p x) : p.1 ∈ atPoint L x ∧ p.2 ∈ atPoint L x := by
  obtain ⟨_,e,m⟩ := a; simp [e,m]

theorem fixed_order {y : Window d} (a : First L (b,c) x) (g : First L (c,b) y) :
    b = c := by
  induction L with
  | nil => obtain ⟨_,e,_⟩ := a; contradiction
  | cons t L ih =>
    have v := (Foot.Offset.Carrier.marked.mp (first_mem g).2).2
    have u := (Foot.Offset.Carrier.marked.mp (first_mem a).2).2
    change oddHit y b = 1 at v
    change oddHit x c = 1 at u
    by_cases p : oddHit x t = 1
    · obtain ⟨T,e,_⟩ := a
      have l : t = b := by simpa [atPoint,p] using congrArg List.head? e
      subst t; obtain ⟨_,f,_⟩ := g
      simpa [atPoint,v] using congrArg List.head? f
    by_cases q : oddHit y t = 1
    · obtain ⟨T,e,_⟩ := g
      have l : t = c := by simpa [atPoint,q] using congrArg List.head? e
      subst t; contradiction
    exact ih (by simpa [First,atPoint,p] using a) (by simpa [First,atPoint,q] using g)

end Ternary.Active.Refine.Foot.Offset.Free
