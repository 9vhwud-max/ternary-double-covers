import Ternary.RobinchatClash

/-! Keeping the slots that are missing from the star. -/
namespace Ternary.Robinchat
open Lower Chart
set_option maxHeartbeats 2680000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem turn (r : Motion d) (hd : Uses L T) :
    Uses (L.map r.box) (T.map r.tag) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  obtain ⟨e,he,hm⟩ := hd b hb
  exact ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,r.fits _ _ hm⟩

theorem rotated (r : Motion d) (hr : Direct r) (ht : Filled [L] M R) :
    Filled [L.map r.box] (M.map r.box) (R.map r.tag) := by
  intro w
  have hm (C : List (Box d)) : total (C.map r.box) (mark w) = total C (mark (r.wd w)) := by
    have hfun : mark w ∘ r.box = mark (r.wd w) := by funext b; simp [mark,r.area]
    simp [total,hfun]
  rcases ht (r.wd w) with ⟨e,he,hw⟩|⟨C,hc,ha⟩|ha
  · exact .inl ⟨_,List.mem_map.mpr ⟨e,he,rfl⟩,hr _ _ hw⟩
  · rw [List.mem_singleton.mp hc] at ha
    refine .inr (.inl ⟨_,List.mem_cons_self,?_⟩)
    unfold Active
    rw [hm]
    simpa [Active,bit,total,Function.comp_def,r.area] using ha
  right;right;rwa [hm]

theorem survive (hd : Uses B S) (u : Cut) : Uses (crop u B) (cutSheets u S) := by
  intro a ha
  obtain ⟨b,hb,hs,rfl⟩ := retained ha
  obtain ⟨e,he,hm⟩ := hd b hb
  exact ⟨e.2,cut_mem.mpr ⟨e,he,marked_head hm hs,rfl⟩,hm.2⟩


/-- The tails of *all* templates missing at the star, not just those
with a free slot. No group assignment or normalization is required. -/
def lostTags : List (Sheet (d+1)) → List (Sheet d)
  | [] => []
  | e::U => if admits none e.1=1 then lostTags U else e.2::lostTags U

theorem divide (S : List (Sheet (d+1))) :
    (cutSheets none S).length+(lostTags S).length=S.length := by
  induction S with
  | nil => rfl
  | cons e S ih =>
    rw [cutSheets,lostTags]
    split <;> simp only [List.length_cons] <;> omega

theorem missing {e : Sheet (d+1)} (he : e∈S) (hp : admits none e.1≠1) :
    e.2∈lostTags S := by
  induction S with
  | nil => cases he
  | cons f S ih =>
    rw [lostTags]
    rcases List.mem_cons.mp he with rfl|ht
    · simp [hp]
    split
    · exact ih ht
    exact List.mem_cons_of_mem _ (ih ht)

theorem colour_sheet (hd : Uses B S) (w : Window d) (hw : Triple B w) :
    Omit (lostTags S) w := by
  obtain ⟨a,ha,hi,hm⟩ := hw 0
  obtain ⟨e,he,hf⟩ := hd a ha
  refine ⟨e.2,missing he ?_,mark_inside hf.2 hm⟩
  intro hp
  obtain ⟨i,hj⟩ := pinned hp
  have hs : a.1=.one i := by simpa [hj] using hf.1
  rw [hs] at hi
  cases hi

end Ternary.Robinchat
