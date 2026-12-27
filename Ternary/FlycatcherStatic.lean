import Ternary.FlycatcherTrack

/-! Testing suffix projections once, without any branch enumeration. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

/-- One sheet per group is enough for a test on the original projections:
the number of surviving singleton occurrences is no longer relevant. -/
def OneSheet (B : List (Box (j+1))) (Z : Sheet j → Prop) :=
  (∀ w, ¬Triple B w) ∨ ∃ e, Z e ∧ ∀ w, Triple B w → Inside e w

def strip (V : List (List (Box (j+1)))) :=
  V.map (fun C => C.map (fun b => b.2))

def Static : {j : Nat} → List (List (Box j)) → (Sheet j → Prop) → Prop
  | 0, _, _ => True
  | d+1, V, Y => Narrow Y ∧ ∃ Z : Sheet d → Prop,
      (∀ e, Y e → Z e.2) ∧ (∀ C∈V, OneSheet C Z) ∧ Static (strip V) Z

theorem one_shield {C : List (Box (j+1))} {Z : Sheet j → Prop}
    (h : OneSheet C Z) (hs : B ⊆ C) : Shield B Z := by
  have lift (w) (hp : Triple B w) : Triple C w := by
    intro a
    obtain ⟨b,hb,he,hm⟩ := hp a
    exact ⟨b,hs hb,he,hm⟩
  rcases h with h|⟨e,he,hi⟩
  · exact ⟨[],Nat.zero_le _,by simp,fun w hw => False.elim (h w (lift w hw))⟩
  exact ⟨[e],by simp,by simpa using he,fun w hw => ⟨e,List.mem_cons_self,hi w (lift w hw)⟩⟩

theorem crop_sub {C : List (Box (j+1))} (hs : B ⊆ C) (u : Cut) :
    crop u B ⊆ C.map (fun b => b.2) := by
  induction B with
  | nil => simp [crop]
  | cons b B ih =>
    have ht := ih (fun _ ha => hs (List.mem_cons_of_mem _ ha))
    rw [crop]
    split
    · intro a ha
      rcases List.mem_cons.mp ha with e|e
      · subst a; exact List.mem_map.mpr ⟨b,hs List.mem_cons_self,rfl⟩
      exact ht e
    exact ht

theorem static_track {D : List (List (Box j))} {Y : Sheet j → Prop}
    (hp : Static D Y) (hs : ∀ B∈A, ∃ C∈D, B ⊆ C) : Track A Y := by
  induction j with
  | zero => trivial
  | succ j ih =>
    obtain ⟨hn,Z,ht,hg,hr⟩ := hp
    refine ⟨hn,Z,ht,?_,?_⟩
    · intro B hb
      obtain ⟨C,hc,hs⟩ := hs B hb
      exact one_shield (hg C hc) hs
    intro u
    apply ih hr
    intro L hl
    obtain ⟨B,hb,rfl⟩ := List.mem_map.mp hl
    obtain ⟨C,hc,hs⟩ := hs B hb
    exact ⟨_,List.mem_map.mpr ⟨C,hc,rfl⟩,crop_sub hs u⟩

theorem certify {Y : Sheet j → Prop} (h : DawnMix.Mixed A.flatten M)
    (he : Solid A) (hp : Static A Y) : 2^j+groups A ≤ A.flatten.length+M.length :=
  tracked h he (static_track hp (fun C hc => ⟨C,hc,fun _ h => h⟩))

end Ternary.Flycatcher
