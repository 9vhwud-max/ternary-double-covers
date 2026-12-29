import Ternary.CraneRise

/-! A uniform deficit of at most one below the binary shift for up to four axes. -/
namespace Ternary.Crane
open Lower Chart
set_option maxHeartbeats 2990000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Rosella
def Standard (n : Nat) :=
  ∀ p : Cuts n → Nat, Quote p → ∃ i, 2^(n-1)≤p [(i,none)]+1

theorem four : Standard 4 := by
  intro p h
  obtain ⟨i,v⟩ := Sandhill.seventh (p:=p) ⟨h.same,h.two,h.high⟩
  exact ⟨i,by omega⟩

theorem small {n : Nat} (e : 0<n) (w : n≤4) : Standard n := by
  rcases (show n=1 ∨ n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl|rfl
  · intro p _
    exact ⟨0,by omega⟩
  · intro p h
    obtain ⟨i,v⟩ := first h
    exact ⟨i,by omega⟩
  · intro p h
    obtain ⟨i,v⟩ := third h
    exact ⟨i,by omega⟩
  exact four

end Ternary.Crane
