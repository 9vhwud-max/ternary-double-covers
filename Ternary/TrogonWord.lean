import Ternary.TrogonStar

/-! Only split assigned words with at least one star. -/
namespace Ternary.Trogon
open Lower Chart
set_option maxHeartbeats 2850000
set_option maxRecDepth 4096

open Poliolimnas Baldibis Greylag
open Rosella
abbrev Quad := Path (Fin 4)

def Starred {I : Type} (X : Path I) := ∃ i, (i,none)∈X

def replaceStar {I : Type} [DecidableEq I] (X : Path I) (i : I) (v : Ltr) : Path I :=
  X.map fun e => if e.1=i then (i,some v) else e

/-- Splitting is only required on faces already carrying a star. -/
structure Rules (p : Quad → Nat) : Prop where
  same : ∀ {X Y}, X.Perm Y → p X=p Y
  two : ∀ {X i}, Valid X → Starred X → Free X i →
    Greylag.four (fun u => p ((i,u)::X))=2*p X
  high : ∀ {X}, Valid X → X.length=4 → Starred X → p X=0 →
    ∃ i, (i,none)∈X ∧ ∀ v, 2≤p (replaceStar X i v)

def fill (p : Quad → Nat) : Field :=
  fun a b c d => p [(0,a),(1,b),(2,c),(3,d)]

variable {p : Quad → Nat}

theorem raise_all (h : Rules p) : High (fill p) := by
  intro a b c d m z
  let x : Quad := [(0,a),(1,b),(2,c),(3,d)]
  have t : Starred x := by
    rcases m with rfl|rfl|rfl|rfl
    · exact ⟨0,by simp [x]⟩
    · exact ⟨1,by simp [x]⟩
    · exact ⟨2,by simp [x]⟩
    exact ⟨3,by simp [x]⟩
  obtain ⟨i,hi,y⟩ := h.high (by simp [Valid,x]) rfl t z
  simp only [x,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hi
  rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,y⟩
  · exact .inr (.inl ⟨rfl,y⟩)
  · exact .inr (.inr (.inl ⟨rfl,y⟩))
  exact .inr (.inr (.inr ⟨rfl,y⟩))

theorem back {α : Type} (u v w : α) (s : List α) :
    (u::v::w::s).Perm (w::u::v::s) :=
  .trans (.cons _ (.swap _ _ _)) (.swap _ _ _)

theorem fourth {α : Type} (u v w z : α) :
    [u,v,w,z].Perm [v,w,z,u] :=
  .trans (.swap _ _ _) (.cons _ (back _ _ _ _).symm)

end Ternary.Trogon
