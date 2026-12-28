import Ternary.RollerPermute

/-! Small palettes with at most two warm permissions need no allowance. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

theorem from_game {X : Palette j} (h : Bound X) (hc : ∀ e∈C, X false e)
    (hw : ∀ e∈W, X true e) : Limit C W 0 := by
  intro A M Q hs ht hq hf
  rw [Nat.add_zero]
  refine h hs ?_ (fun e u => hw _ (hq u)) hf
  intro B hb ne
  obtain ⟨e,he,m⟩ := ht B hb ne
  exact ⟨e,hc _ he,m⟩

theorem short (h : C.length+W.length≤3) (g : W.length≤2) : Limit C W 0 := by
  rcases W with _|⟨x,_|⟨y,_|⟨z,R⟩⟩⟩
  · rcases C with _|⟨e,_|⟨f,_|⟨g,_|⟨t,L⟩⟩⟩⟩
    · apply from_game (shuffle (game j) (free j) (free j) (free j) false false false (by simp)) <;> simp [triple]
    · apply from_game (shuffle (game j) e (free j) (free j) false false false (by simp)) <;> simp [triple]
    · apply from_game (shuffle (game j) e f (free j) false false false (by simp)) <;> simp [triple]
    · apply from_game (shuffle (game j) e f g false false false (by simp)) <;> simp [triple]
    simp at h
  · rcases C with _|⟨e,_|⟨f,_|⟨g,L⟩⟩⟩
    · apply from_game (shuffle (game j) x (free j) (free j) true false false (by simp)) <;> simp [triple]
    · apply from_game (shuffle (game j) e x (free j) false true false (by simp)) <;> simp [triple]
    · apply from_game (shuffle (game j) e f x false false true (by simp)) <;> simp [triple]
    simp at h
  · rcases C with _|⟨e,_|⟨f,L⟩⟩
    · apply from_game (shuffle (game j) x y (free j) true true false (by simp)) <;> simp [triple]
    · apply from_game (shuffle (game j) e x y false true true (by simp)) <;> simp [triple]
    simp at h
  simp at g

end Ternary.Roller
