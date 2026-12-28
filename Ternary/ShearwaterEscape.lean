import Ternary.ShearwaterTwelve

/-! A deficient nonempty cover needs an ordinary component of order at least thirteen. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem pieces {V : List (List (Box d))} (h : Mixed V.flatten M)
    (g : Flycatcher.Solid V) (f : ∀ C∈V, C.length≤12) (x : V.flatten≠[]) :
    2^d+1≤V.flatten.length+M.length :=
  Rosefinch.strict h g (fun C m => twelve d _ (all_twice h g m) (f C m)) x

theorem escape (h : Mixed A M) (x : A≠[]) (a : A.length+M.length≤2^d) :
    ∃ C, Island A C ∧ Twice C ∧ 13≤C.length ∧
      (2^d*C.length<CometCore.weight C ∨
        2^d*C.length=CometCore.weight C ∧ ¬Panel C) := by
  obtain ⟨C,c,t,_,e⟩ := obstacle h x a
  refine ⟨C,c,t,?_,e⟩
  apply Nat.le_of_not_gt;intro s
  obtain ⟨u,v⟩ := twelve d _ t (by omega)
  rcases e with e|⟨e,w⟩
  · omega
  exact w (v (Nat.le_of_eq e))

theorem component (h : Double A) (s : ∀ C, Island A C → C.length≤12) :
    2^d+1≤A.length := by
  apply Nat.le_of_not_gt;intro k
  have q : Mixed A [] := fun t => by simpa [tally] using h t
  have ne : A≠[] := by
    rintro rfl
    have v (n) : Nonempty (Point n) := by
      induction n with
      | zero => exact ⟨()⟩
      | succ n ih => exact ⟨(0, Classical.choice ih)⟩
    have := h (Classical.choice (v d))
    simp [tally] at this
  obtain ⟨C,x,_,g,_⟩ := escape q ne (by simp;omega)
  have := s _ x
  omega

end Ternary.Shearwater
