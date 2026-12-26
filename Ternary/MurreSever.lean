import Ternary.MurreDimer

/-! Opening an even layer at any specified port by removing one edge. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

theorem orient (z : Box d) (b : Rod z) (p : Point d) (h : hit z p > 0) :
    ∃ q, ∀ x, hit z x = pin p x + pin q x := by
  obtain ⟨_,a,c,e⟩ := b
  by_cases g : p = a
  · exact g.symm ▸ (show ∃ q, ∀ x, hit z x = pin a x + pin q x from ⟨c,e⟩)
  by_cases f : p = c
  · subst c
    exact ⟨a,fun x => (e x).trans (Nat.add_comm _ _)⟩
  rw [e,absent _ _ g,absent _ _ f] at h
  omega

theorem remove (A : List (Box d)) (h : Dims A) (p : Point d) (m : tally A p > 0) :
    ∃ q B, Dims B ∧ ∀ x, tally B x + (pin p x + pin q x) = tally A x := by
  induction A with
  | nil => exact False.elim ((Nat.lt_irrefl 0) m)
  | cons z A ih =>
    have a : Dims A := fun w j => h w (List.mem_cons_of_mem z j)
    have step (x) : tally (z::A) x = hit z x + tally A x := total_cons z A (fun b => hit b x)
    by_cases e : hit z p > 0
    · obtain ⟨q,g⟩ := orient z (h z List.mem_cons_self) p e
      refine ⟨q,A,a,fun x => ?_⟩
      rw [step,g,Nat.add_comm]
    · rw [step] at m
      obtain ⟨q,B,b,k⟩ := ih a (by omega)
      refine ⟨q,z::B,?_,fun x => ?_⟩
      · intro v f
        rcases List.mem_cons.mp f with rfl|g
        · exact h _ List.mem_cons_self
        · exact b _ g
      · change hit z x + tally B x + _ = _
        rw [step,Nat.add_assoc,k]

theorem second_port {f : Point d → Nat} (v : Valid f) (o : OpenAt f)
    (e : weight f % 2 = 0) (p : Point d) :
    ∃ q, Match f (fun x => pin p x + pin q x) := by
  obtain ⟨A,a,h⟩ := o p
  have z (x) : tally A x = f x := by simpa [e] using h x
  obtain ⟨q,B,b,k⟩ := remove A a p (by rw [z];rcases v p with u|u <;> omega)
  exact ⟨q,B,b,fun x => (k x).trans (z x)⟩

end Ternary.Murre
