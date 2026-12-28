import Ternary.PomarineActive

/-! Any single-label letter can pay for every lost test with one sheet. -/
namespace Ternary.Pomarine
open Lower Chart
set_option maxHeartbeats 2690000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

/-- Every letter child sees some witness of every triple. -/
theorem catches (v : Fin 3) (ht : ∀ b∈crop (some v) B, Matches e b) (w : Window d)
    (hw : Triple B w) : Inside e w := by
  obtain ⟨i,hi⟩ := (by decide : ∀ j : Fin 3, ∃ t, shows (some j) (.omitOne t)=1) v
  obtain ⟨b,hb,he,hm⟩ := hw i
  exact mark_inside (ht _ (crop_mem hb _ (by rwa [he]))) hm

theorem busy (hp : Occupied B) {w : Window d} (hw : Triple B w) : 4≤lives B := by
  have h0 : B≠[] := by
    obtain ⟨b,hb,_⟩ := hw 0
    exact List.ne_nil_of_mem hb
  have hh := three_children hw
  change _≤lives B at hh
  unfold Occupied at hp
  simp [Greylag.live,hp,h0] at hh
  exact hh

structure Receipt (B : List (Box (d+1))) (S : List (Sheet (d+1))) (F : List (Sheet d)) : Prop where
  slots : (cutSheets none S).length+F.length≤S.length
  covers : ∀ w, Triple B w → Omit F w
  full : 1≤F.length → 4≤lives B
  different : 2≤F.length → ∀ i, Many (crop (some i) B)

theorem offer (hd : Uses B S) (hp : Occupied B) : ∃ F, Receipt B S F := by
  by_cases hh : ∃ w, Triple B w
  · obtain ⟨z,hz⟩ := hh
    have hm := divide S
    have hf : 1≤(lostTags S).length := by
      obtain ⟨e,he,_⟩ := colour_sheet hd z hz
      exact List.length_pos_of_mem he
    by_cases ha : ∃ i, ∃ e : Sheet d, ∀ b∈crop (some i) B, Matches e b
    · obtain ⟨i,e,he⟩ := ha
      exact ⟨[e],⟨by rw [List.length_singleton];omega,
        fun w hw => ⟨_,List.mem_cons_self,catches i he w hw⟩,
        fun _ => busy hp hz,fun h => by simp at h⟩⟩
    exact ⟨lostTags S,⟨Nat.le_of_eq hm,colour_sheet hd,fun _ => busy hp hz,
      fun _ i h => ha ⟨i,h⟩⟩⟩
  exact ⟨[],⟨cut_bound _ _,fun w hw => False.elim (hh ⟨w,hw⟩),
    fun h => by simp at h,fun h => by simp at h⟩⟩

end Ternary.Pomarine
