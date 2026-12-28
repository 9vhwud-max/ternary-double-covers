import Ternary.BluethroatClique

/-! Delete a common singleton column without disturbing the other slots. -/
namespace Ternary.Bluethroat
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

theorem keep_axis (i : Fin (d+1)) (j : Fin d) :
    ∃ k : Fin (d+1), ∀ b : Box (d+1), axis (shrink b i) j=axis b k := by
  induction d with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨j.succ,fun _ => rfl⟩
    | succ i =>
      cases j using Fin.cases with
      | zero => exact ⟨0,fun _ => rfl⟩
      | succ j =>
        obtain ⟨k,e⟩ := ih i j
        exact ⟨k.succ,fun b => e b.2⟩

theorem keep_panel (h : Panel L) (i : Fin (d+1)) (v : Fin 3) :
    Panel (restrictList L i v) := by
  intro j
  obtain ⟨k,e⟩ := keep_axis i j
  rcases h k with t|⟨a,t⟩
  · left;intro c m
    obtain ⟨b,x,rfl⟩ := List.mem_map.mp m
    rw [e];exact t b (List.mem_filter.mp x).1
  right;refine ⟨a,fun c m => ?_⟩
  obtain ⟨b,x,rfl⟩ := List.mem_map.mp m
  rw [e];exact t b (List.mem_filter.mp x).1

theorem split_panel (h : Panel L) : Pure L ∨
    ∃ (i : Fin (d+1)) (v : Fin 3), ∀ b∈L, axis b i=.one v := by
  by_cases x : ∃ (i : Fin (d+1)) (v : Fin 3), ∀ b∈L, axis b i=.one v
  · exact .inr x
  left;apply Woodcock.no_singles
  intro i
  rcases h i with f|⟨v,g⟩
  · suffices a : total L (HaloAxis.flag i)=total L (fun _ => 0) by
      rw [a,total_const,Nat.zero_mul]
    unfold total
    apply congrArg List.sum
    apply List.map_congr_left
    intro b m
    have e := f b m
    cases k : axis b i with
    | one v => simp [k,zed] at e
    | omitOne v =>
      simp [HaloAxis.flag,k,(by decide +kernel : ∀ v, size (.omitOne v)=2) v]
  exact False.elim (x ⟨i,v,g⟩)

end Ternary.Bluethroat
