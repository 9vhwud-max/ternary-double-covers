import Ternary.GoldcrestTwo

/-! Two hitting occurrences and their common leading letter. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

def Meet (b c : Box j) := ∃ x, hit b x=1 ∧ hit c x=1
def AllMeet (L : List (Box j)) := ∀ b∈L, ∀ c∈L, Meet b c
def Apart (L D : List (Box j)) := ∀ b∈L, ∀ c∈D, ¬Meet b c

theorem side01 (s : Side) (a : Fin 3) : s.hit a=0 ∨ s.hit a=1 := by
  cases s <;> simp [Side.hit] <;> grind

theorem hit01 (b : Box j) (x : Point j) : hit b x=0 ∨ hit b x=1 := by
  induction j with
  | zero => exact Or.inr rfl
  | succ j ih =>
    rcases side01 b.1 x.1 with h|h <;> rcases ih b.2 x.2 with e|e <;> simp [hit,h,e]

theorem hit_split {b : Box (j+1)} {x : Point (j+1)} (h : hit b x=1) :
    b.1.hit x.1=1 ∧ hit b.2 x.2=1 := by
  rcases side01 b.1 x.1 with e|e
  · simp [hit,e] at h
  exact ⟨e,by simpa [hit,e] using h⟩

theorem common_letter {b : Box (j+1)} {a : Fin 3} (h : AllMeet B)
    (hb : b∈B) (hs : b.1=.one a) : ∀ c∈B, c.1.hit a=1 := by
  intro c hc
  obtain ⟨x,hx,hy⟩ := h b hb c hc
  have ht := (hit_split hx).1
  have hp : x.1=a := by simpa [hs,Side.hit] using ht
  rw [←hp]
  exact (hit_split hy).1

theorem tally_head (b : Box j) (L : List (Box j)) (x : Point j) :
    tally (b::L) x=hit b x+tally L x := by simp [tally]

theorem tally_mem {x : Point j} {b : Box j} (hb : b∈L) (h : hit b x=1) :
    0<tally L x := by
  induction L with
  | nil => cases hb
  | cons c L ih =>
    rw [tally_head]
    rcases List.mem_cons.mp hb with e|e
    · subst c;omega
    have := ih e
    omega

theorem tally_witness {x : Point j} (h : 0<tally L x) : ∃ b∈L, hit b x=1 := by
  induction L with
  | nil => cases h
  | cons b L ih =>
    rw [tally_head] at h
    rcases hit01 b x with e|e
    · obtain ⟨c,hc,hx⟩ := ih (by omega)
      exact ⟨c,List.mem_cons_of_mem _ hc,hx⟩
    exact ⟨b,List.mem_cons_self,e⟩

end Ternary.Goldcrest
