import Ternary.AracariCover

/-! The mixed floor through six axes and the full-mask equality case. -/
namespace Ternary.Aracari
open Lower Chart
set_option maxHeartbeats 2530000
set_option maxRecDepth 4096

open Joint hiding row
open DawnMix Hillstar
variable {A U : List (Box 6)}

theorem full6 (h : Mixed A U) (n : A.length+U.length≤64) (k : C U 6≠0) :
    A.length=0 ∧ U.length=64 := by
  obtain ⟨a,t,q⟩ := tight64 h n k
  have f : A.length=0 := by
    apply all_pure (by omega) k
    intro i v p
    obtain ⟨b,w⟩ := low (i:=i) (v:=v) h a t
    exact clean (letter h i v) b w (minus6_eq h q i v) p
  have := floor6 h
  omega

theorem through6 {d : Nat} {S M : List (Box d)} (h : Mixed S M) (u : d≤6) :
    2^d ≤ S.length+M.length := by
  have w : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  rcases w with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have p := massCount h
    by_cases a : S.length=0
    · by_cases b : M.length=0
      · simp [List.length_eq_zero_iff.mp a,List.length_eq_zero_iff.mp b,total] at p
      · omega
    · omega
  · have := one h; omega
  · have := (two h).1; omega
  · have := (three h).1; omega
  · have := Hillstar.four h; omega
  · exact Kokako.floor h
  · exact floor6 h

end Ternary.Aracari
