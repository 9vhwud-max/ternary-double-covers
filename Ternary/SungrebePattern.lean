import Ternary.CootThree

/-! A cut distinguishing two different singleton patterns. -/
namespace Ternary.Sungrebe
open Lower Chart
set_option maxHeartbeats 2660000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}

/-- Only the positions of the singletons matter for this relation. -/
def Aligned : {d : Nat} → Sheet d → Sheet d → Prop
  | 0, _, _ => True
  | _+1, e, f => admits none e.1=admits none f.1 ∧ Aligned e.2 f.2

def Stable (r : Motion d) :=
  Direct r ∧ ∀ e f, Aligned e f → Aligned (r.tag e) (r.tag f)

theorem idle (d : Nat) : Stable (still d) :=
  ⟨fun _ _ h => h,fun _ _ h => h⟩

theorem precede {r : Motion (d+1)} (hr : Stable r) :
    Stable (thenDo (behind r) (exchange d)) := by
  constructor
  · intro e w hw
    have hh := hr.1 e.2 (w.1,w.2.2) hw.2
    exact ⟨hh.1,hw.1,hh.2⟩
  intro e f h
  have hh := hr.2 _ _ h.2
  exact ⟨hh.1,h.1,hh.2⟩

theorem difference {a b : Sheet (d+1)} (h : ¬Aligned a b) :
    ∃ r : Motion (d+1), Stable r ∧ admits none (r.tag a).1≠admits none (r.tag b).1 := by
  induction d with
  | zero => exact ⟨still _,idle _,fun h1 => h ⟨h1,trivial⟩⟩
  | succ d ih =>
    by_cases he : admits none a.1=admits none b.1
    · obtain ⟨r,hr,hi⟩ := ih (a:=a.2) (b:=b.2) (fun ht => h ⟨he,ht⟩)
      exact ⟨_,precede hr,hi⟩
    exact ⟨still _,idle _,he⟩

def widen : {d : Nat} → Sheet d → Sheet d
  | 0, _ => ()
  | _+1, e => (if admits none e.1=1 then e.1 else none,widen e.2)

theorem pinned {s : Option Side} (h : admits none s=1) : ∃ a, s=some (.one a) := by
  cases s with
  | none => cases h
  | some t => cases t <;> rename_i a <;> revert h a <;> decide

theorem broaden {s : Option Side} {u : Cut} (h : admits none s≠1) (hs : admits u s=1) :
    admits u none=1 := by
  cases u with
  | none => exact False.elim (h hs)
  | some a => rfl

theorem larger (e : Sheet d) (w : Window d) (hw : Inside e w) : Inside (widen e) w := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨?_,ih _ _ hw.2⟩
    simp only [widen]
    split
    · exact hw.1
    exact broaden (by assumption) hw.1

end Ternary.Sungrebe
