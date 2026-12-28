import Ternary.NoddyClose

/-! Move previously issued sheets through coordinate changes. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


/-- On later branches we must be able to move sheets, not just groups. -/
def Carries (r : Motion j) :=
  ∀ e w, Inside e (r.wd w) → Inside (r.tag e) w

theorem stay (j) : Carries (still j) := fun _ _ h => h

theorem compose {r s : Motion j} (f : Carries r) (g : Carries s) :
    Carries (thenDo r s) := fun _ _ h => g _ _ (f _ _ h)

theorem under {r : Motion j} (f : Carries r) : Carries (behind r) :=
  fun _ _ h => ⟨h.1,f _ _ h.2⟩

theorem switch (j) : Carries (exchange j) :=
  fun _ _ h => ⟨h.2.1,h.1,h.2.2⟩

theorem rear (j) : Carries (last j) := by
  induction j with
  | zero => exact stay 1
  | succ j ih => exact compose (switch _) (under ih)

theorem reorder (e f : Sheet j) :
    ∃ r : Motion j, Carries r ∧ Agree true (r.tag e) true (r.tag f) := by
  induction j with
  | zero => exact ⟨still 0,stay _,trivial⟩
  | succ j ih =>
    obtain ⟨r,h,hr⟩ := ih e.2 f.2
    by_cases v : e.1=none ∧ f.1=none
    · refine ⟨thenDo (behind r) (last j),compose (under h) (rear _),?_⟩
      change Agree true ((last j).tag (e.1,r.tag e.2)) true ((last j).tag (f.1,r.tag f.2))
      rw [last_tag,last_tag,v.1,v.2]
      exact put_agree _ _ _ hr
    refine ⟨behind r,under h,?_,agree_early hr⟩
    exact fun _ _ he hf => False.elim (v ⟨he,hf⟩)

end Ternary.Oilbird
