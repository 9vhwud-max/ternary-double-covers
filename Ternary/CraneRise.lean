import Ternary.CraneTriangle

/-! The zero rule on two stars already forces the needed bounds for two and three axes. -/
namespace Ternary.Crane
open Lower Chart
set_option maxHeartbeats 2990000
set_option maxRecDepth 4096

open Poliolimnas Greylag Leafbird Rosella
def triple (p : Cuts 3 → Nat) : Layer :=
  fun a b c => p [(0,a),(1,b),(2,c)]

theorem third {p : Cuts 3 → Nat} (h : Quote p) : ∃ i, 3≤p [(i,none)] := by
  apply Classical.byContradiction
  intro r
  have m (i : Fin 3) : p [(i,none)]≤2 := by
    have : ¬3≤p [(i,none)] := fun z => r ⟨i,z⟩
    omega
  have a := beam h 0 1 2 (by decide) (sheetA (triple p))
    (fun _ _ => h.same (Trogon.back _ _ _ _).symm) (m 0)
  have b' := beam h 1 0 2 (by decide) (sheetB (triple p))
    (fun _ _ => h.same (.cons _ (.swap _ _ _))) (m 1)
  have c := beam h 2 0 1 (by decide) (sheetC (triple p))
    (fun _ _ => rfl) (m 2)
  refine triangle (l:=triple p) a b' c ?_ ?_ ?_
  · intro i z
    let X : Cuts 3 := [(0,some i),(1,none),(2,none)]
    obtain ⟨j,b,w⟩ := h.high (by simp [Valid,X]) rfl
      (show Trogon.Starred X from ⟨1,by simp [X]⟩) z
    simp [X] at b
    rcases b with rfl|rfl
    · exact .inr w
    exact .inl w
  · intro i z
    let X : Cuts 3 := [(0,none),(1,some i),(2,none)]
    obtain ⟨j,b,w⟩ := h.high (by simp [Valid,X]) rfl
      (show Trogon.Starred X from ⟨0,by simp [X]⟩) z
    simp [X] at b
    rcases b with rfl|rfl
    · exact .inr w
    exact .inl w
  · intro i z
    let X : Cuts 3 := [(0,none),(1,none),(2,some i)]
    obtain ⟨j,b,w⟩ := h.high (by simp [Valid,X]) rfl
      (show Trogon.Starred X from ⟨0,by simp [X]⟩) z
    simp [X] at b
    rcases b with rfl|rfl
    · exact .inr w
    exact .inl w

theorem first {p : Cuts 2 → Nat} (h : Quote p) : ∃ i, 1≤p [(i,none)] := by
  apply Classical.byContradiction
  intro r
  have m (i : Fin 2) : p [(i,none)]=0 :=
    Nat.eq_zero_of_not_pos (fun z => r ⟨i,z⟩)
  have x : Greylag.four (fun u => p [(0,u),(1,none)])=2*p [(1,none)] :=
    h.two (by simp [Valid]) ⟨1,by simp⟩ (by simp [Free])
  have y : Greylag.four (fun u => p [(0,none),(1,u)])=2*p [(0,none)] := by
    rw [funext (show ∀ u, p [(0,none),(1,u)]=p [(1,u),(0,none)] from
      fun _ => h.same (.swap _ _ _))]
    exact h.two (by simp [Valid]) ⟨0,by simp⟩ (by simp [Free])
  simp only [Greylag.four,m] at x y
  let X : Cuts 2 := [(0,none),(1,none)]
  obtain ⟨i,b,w⟩ := h.high (by simp [X,Valid]) rfl
    (show Trogon.Starred X from ⟨0,by simp [X]⟩) (by unfold X;omega)
  simp [X] at b
  rcases b with rfl|rfl
  · have : 2≤p [(0,some 0),(1,none)] := w 0
    omega
  have : 2≤p [(0,none),(1,some 0)] := w 0
  omega

end Ternary.Crane
