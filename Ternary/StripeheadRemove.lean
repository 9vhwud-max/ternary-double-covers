import Ternary.QueenbirdOrigins

/-! Removing a list of distinct keys from a partition. -/
namespace Ternary.Stripehead
open Cycle Lift
set_option maxHeartbeats 6430000
set_option maxRecDepth 6436

open Maskedowl Harlequin Queenbird
variable {α : Type} {d h : Nat}

private theorem resident (b : Box d) : ∃ x : Point d, hit b x = 1 := by
  induction d with
  | zero => exact ⟨(), rfl⟩
  | succ n ih =>
    obtain ⟨x,w⟩ := ih b.2
    have h : ∃ a, b.1.hit a = 1 := by
      cases b.1 with
      | one v => exact ⟨v,by simp [Side.hit]⟩
      | omitOne v =>
        have p : ∀ u : Fin 3, ∃ a, (Side.omitOne u).hit a=1 := by decide
        exact p v
    obtain ⟨a,p⟩ := h
    exact ⟨(a,x),by change b.1.hit a * hit b.2 x=1; rw [p,w]⟩

theorem pick_out {L : List α} {a : α} (p : α → Box d) (v : a∈L) :
    ∃ M : List α, (∀ x ∈ L, x ≠ a → x ∈ M) ∧ L.length = 1+M.length ∧
      ∀ y, tally (L.map p) y = hit (p a) y + tally (M.map p) y := by
  obtain ⟨S,T,rfl⟩ := List.append_of_mem v
  refine ⟨S++T,?_,by simp;omega,?_⟩
  · simp only [List.mem_append,List.mem_cons]
    grind
  · intro y
    simp only [List.map_append,count_join,List.map_cons]
    simp [tally];omega

theorem separate (p : α → Box d) (L : List α)
    (h : ∀ x, tally (L.map p) x ≤ 1) : L.Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have z (x : Point d) : hit (p a) x + tally (L.map p) x ≤ 1 := h x
    refine List.nodup_cons.mpr ⟨?_,ih (fun x => by have := z x;omega)⟩
    intro e
    obtain ⟨M,_,_,u⟩ := pick_out p e
    obtain ⟨x,f⟩ := resident (p a)
    have := z x
    rw [u,f] at this
    omega

theorem remove {L W : List α} (p : α → Box d)
    (n : W.Nodup) (v : ∀ x ∈ W, x∈L) :
    ∃ M : List α, L.length = W.length+M.length ∧
      ∀ x, tally (L.map p) x = tally (W.map p) x + tally (M.map p) x := by
  induction W generalizing L with
  | nil => exact ⟨L,by simp,fun _ => by simp [tally]⟩
  | cons u W ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp n
    obtain ⟨M,s,k,j⟩ := pick_out p (v u (by simp))
    have t : ∀ y ∈ W, y∈M := by
      intro y e
      apply s y (v y (List.mem_cons_of_mem _ e))
      intro eq
      exact a (eq ▸ e)
    obtain ⟨N,g,w⟩ := ih b t
    refine ⟨N,by rw [List.length_cons];omega,?_⟩
    intro x
    rw [j,w]
    change _ = (hit (p u) x + tally (W.map p) x)+_
    omega

end Ternary.Stripehead
