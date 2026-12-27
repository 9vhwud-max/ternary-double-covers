import Ternary.GoldcrestBarrier

/-! Recognizing cliques in either direction and attaining the two-group price. -/
namespace Ternary.Goldcrest
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

theorem distinct_letters : ∀ s t : Side, isPair s=1 → isPair t=1 →
    ∃ i, s.hit i=1 ∧ t.hit i=1 := by
  intro s t
  cases s <;> cases t <;> rename_i a b <;> revert a b <;> decide

theorem meet_template {e : Sheet j} {b c : Box j}
    (h : Matches e b) (g : Matches e c) : Meet b c := by
  induction j with
  | zero => exact ⟨(),rfl,rfl⟩
  | succ j ih =>
    obtain ⟨x,hb,hc⟩ := ih h.2 g.2
    have hs : ∃ i, b.1.hit i=1 ∧ c.1.hit i=1 := by
      have hp := h.1
      have hq := g.1
      cases he : e.1 with
      | none =>
        simp [he] at hp hq
        exact distinct_letters _ _ hp hq
      | some s =>
        simp [he] at hp hq
        rw [hp,hq]
        have : ∀ t : Side, ∃ v, t.hit v=1 ∧ t.hit v=1 := by
          intro t;cases t <;> rename_i a <;> revert a <;> decide
        exact this _
    obtain ⟨i,hi,ht⟩ := hs
    exact ⟨(i,x),by simp [hit,hi,hb],by simp [hit,ht,hc]⟩

theorem character (ht : Twice L) :
    AllMeet L ↔ ∃ e : Sheet j, ∀ b∈L, Matches e b := by
  refine ⟨fun h => clique_form h ht,?_⟩
  rintro ⟨_,h⟩ b hb c hc
  exact meet_template (h b hb) (h c hc)

theorem separated (h : DawnMix.Mixed (L++D) M) (ht : Twice L) :
    Apart L D := by
  rintro b hb c hc ⟨x,hx,hy⟩
  have h1 := tally_mem hb hx
  have h2 := tally_mem hc hy
  have h3 := h x
  rw [joined] at h3
  have h4 := ht x
  omega

def fourMasks : List (Box 3) :=
  (.omitOne 0,.omitOne 0,.one 0,())::(.omitOne 0,.omitOne 0,.omitOne 0,())::rest

theorem sharp_mixed : DawnMix.Mixed (red++blue) fourMasks := by
  rintro ⟨a,b,c,⟨⟩⟩
  revert a b c
  decide +kernel

theorem sharp_pair : AllMeet red ∧ AllMeet blue ∧ Apart red blue ∧
    (red++blue).length+fourMasks.length=2^3+2 := by
  have rb : red∈sample := by simp [sample]
  have bb : blue∈sample := by simp [sample]
  have h (L) (hl : L∈sample) : AllMeet L := by
    obtain ⟨e,_,hf⟩ := sample_fits L hl
    exact fun b hb c hc => meet_template (hf b hb) (hf c hc)
  have he : Twice red := by
    rintro ⟨a,b,c,⟨⟩⟩
    revert a b c
    decide +kernel
  exact ⟨h red rb,h blue bb,separated sharp_mixed he,by decide +kernel⟩

def finalSwap := behind (behind (behind (behind (exchange 0))))

theorem repaired : Agree false (finalSwap.tag leftHead) false (finalSwap.tag clipped) :=
  (test_iff _ _ _ _).mp (by decide +kernel)

end Ternary.Goldcrest
