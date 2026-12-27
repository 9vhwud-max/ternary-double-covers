import Ternary.FlycatcherStatic

/-! Templates for projected marks, with an arbitrary chosen omission class. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

/-- A box under a sheet has the prescribed side in a fixed slot
and any pair in a free slot. -/
def Matches : {j : Nat} → Sheet j → Box j → Prop
  | 0, _, _ => True
  | _+1, e, b =>
    (match e.1 with
     | none => isPair b.1=1
     | some s => b.1=s) ∧ Matches e.2 b.2

theorem mark_inside {e : Sheet j} {b : Box j} {w : Window j}
    (hm : Matches e b) (hw : mark w b=1) : Inside e w := by
  induction j with
  | zero => trivial
  | succ j ih =>
    have he : overlap w.1 b.1*vol w.2 b.2%2=1 := hw
    rw [Nat.mul_mod] at he
    have ht : overlap w.1 b.1%2=1 ∧ vol w.2 b.2%2=1 := by
      by_cases hx : overlap w.1 b.1%2=0
      · simp [hx] at he
      by_cases hz : vol w.2 b.2%2=0
      · simp [hz] at he
      omega
    refine ⟨?_,ih hm.2 ht.2⟩
    have ha := hm.1
    change admits w.1 e.1=1
    cases h : e.1 with
    | some s =>
      simp [h] at ha
      rw [admits,←ha]
      exact ht.1
    | none =>
      simp [h] at ha
      have hu : w.1≠none := by
        intro hn
        have hv := ht.1
        rw [hn] at hv
        have hz : ∀ s : Side, isPair s=1 → overlap none s%2≠1 := by
          intro s; cases s <;> rename_i a <;> revert a <;> decide
        exact hz _ ha hv
      simp [admits,hu]

/-- The other two colours and all singleton occurrences are unrestricted. -/
theorem by_colour {Z : Sheet j → Prop} {e : Sheet j} (hz : Z e) (a : Fin 3)
    (hp : ∀ b∈B, b.1=Side.omitOne a → Matches e b.2) : OneSheet B Z := by
  refine .inr ⟨e,hz,?_⟩
  intro w h
  obtain ⟨b,hb,ha,hm⟩ := h a
  exact mark_inside (hp b hb ha) hm

theorem no_variation {Z : Sheet j → Prop} (h : flat B) : OneSheet B Z := by
  left
  intro w hp
  obtain ⟨a,ha,ea,_⟩ := hp 0
  obtain ⟨b,hb,eb,_⟩ := hp 1
  have := ea.symm.trans ((h a ha b hb).trans eb)
  exact (by decide : Side.omitOne 0 ≠ Side.omitOne 1) this

theorem template_shield {e : Sheet (j+1)} {Z : Sheet j → Prop}
    (hm : ∀ b∈B, Matches e b) (hz : e.1=none → Z e.2) : OneSheet B Z := by
  cases he : e.1 with
  | some s =>
    have eq (b) (hb : b∈B) : b.1=s := by simpa [he] using (hm b hb).1
    exact no_variation (fun a ha b hb => (eq a ha).trans (eq b hb).symm)
  | none => exact by_colour (hz he) 0 (fun b hb _ => (hm b hb).2)

end Ternary.Flycatcher
