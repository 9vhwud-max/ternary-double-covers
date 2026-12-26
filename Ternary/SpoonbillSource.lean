import Ternary.SpoonbillLegal

/-! A pair of consecutive sources in a transitive part. -/
namespace Ternary.Spoonbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl Razorbill
variable {α : Type} {S : Tile α → Prop} {D : Base α} {T : α → α → Bool} {J K : Mask α}
variable {a b c d e i j k l : α} {u v w : Tile α}

theorem source {L : List α} (h : Tournament T) (g : Clear T L) (u : L ≠ []) :
    ∃ a ∈ L, ∀ i ∈ L, a ≠ i → T a i = true := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    by_cases e : L = []
    · subst L; exact ⟨a,by simp,by simp⟩
    have gg : Clear T L := fun _ _ _ p q r =>
      g _ _ _ (List.mem_cons_of_mem _ p) (List.mem_cons_of_mem _ q)
        (List.mem_cons_of_mem _ r)
    obtain ⟨b,hb,f⟩ := ih gg e
    cases x : T a b with
    | false =>
      refine ⟨b,List.mem_cons_of_mem _ hb,?_⟩
      intro c hc n
      rcases List.mem_cons.mp hc with rfl|v
      · exact flip h (Ne.symm n) x
      · exact f c v n
    | true =>
      refine ⟨a,by simp,?_⟩
      intro c hc n
      by_cases v : b = c
      · exact v ▸ x
      cases p : T a c with
      | true => rfl
      | false =>
        have m := f c ((List.mem_cons.mp hc).resolve_left (Ne.symm n)) v
        exact False.elim (g a b c (by simp) (List.mem_cons_of_mem _ hb) hc
          ⟨x,m,flip h n p⟩)

/-- The first two vertices in an acyclic tournament agree on the rest. -/
theorem source_pair {L : List α} (h : Tournament T) (g : Clear T L) (hc : c ∈ L)
    (hd : d ∈ L) (cd : c ≠ d) :
    ∃ i ∈ L, ∃ j ∈ L, i ≠ j ∧ ∀ k ∈ L, k ≠ i → k ≠ j → T i k = T j k := by
  obtain ⟨i,hi,v⟩ := source h g (by intro e; simp [e] at hc)
  let M := L.filter fun k => decide (k ≠ i)
  have mem (k : α) : k ∈ M ↔ k ∈ L ∧ k ≠ i := by simp [M]
  have ne : M ≠ [] := by
    intro e
    have q (k : α) (m : k ∈ L) : k = i := by
      have y := mem k
      simp [e,m] at y
      exact y
    exact cd ((q c hc).trans (q d hd).symm)
  have cl : Clear T M := fun a b c ma mb mc =>
    g _ _ _ ((mem a).mp ma).1 ((mem b).mp mb).1 ((mem c).mp mc).1
  obtain ⟨j,hj,w⟩ := source h cl ne
  obtain ⟨mj,ji⟩ := (mem j).mp hj
  refine ⟨i,hi,j,mj,Ne.symm ji,?_⟩
  intro k hk ni nj
  rw [v k hk (Ne.symm ni),w k ((mem k).mpr ⟨hk,ni⟩) (Ne.symm nj)]

end Ternary.Spoonbill
