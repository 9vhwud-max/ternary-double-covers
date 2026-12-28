import Ternary.WheatearDeficit

/-! Every clique partial double is a panel, even with repeated occurrences. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

theorem fitted {e : Sheet d} (h : ∀ b∈A, Matches e b) : Panel A := by
  induction d with
  | zero => intro i;exact Fin.elim0 i
  | succ n ih =>
    have q : Panel (Row A) := ih (e:=e.2) (fun a m => by
      obtain ⟨b,w,rfl⟩ := List.mem_map.mp m
      exact (h b w).2)
    intro i
    cases i using Fin.cases with
    | zero =>
      cases k : e.1 with
      | none =>
        left;intro c m
        have g := (h c m).1
        change zed c.1=0
        rw [k] at g
        cases t : c.1 <;> simp [t,isPair,zed] at g ⊢
      | some s =>
        have t (c) (m : c∈A) : c.1=s := by
          have g := (h c m).1
          rw [k] at g
          exact g
        cases s with
        | one v => exact .inr ⟨v,t⟩
        | omitOne v =>
          left;intro c m
          change zed c.1=0
          rw [t c m];rfl
    | succ i =>
      rcases q i with y|⟨v,y⟩
      · exact .inl (fun b m => y b.2 (List.mem_map_of_mem m))
      exact .inr ⟨v,fun b m => y b.2 (List.mem_map_of_mem m)⟩

theorem clique (h : AllMeet A) (p : Twice A) : Panel A := by
  obtain ⟨e,g⟩ := clique_form h p
  exact fitted g

end Ternary.Bluethroat
