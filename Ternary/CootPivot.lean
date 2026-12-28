import Ternary.RockjumperOdd

/-! A common change of coordinates or a single point sheet. -/
namespace Ternary.Coot
open Lower Chart
set_option maxHeartbeats 2650000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}

/-- The ordinary groups may reuse templates. Empty groups use no slot. -/
def Drawn (A : List (List (Box d))) (T : List (Sheet d)) : Prop :=
  ∀ C∈A, C≠[] → ∃ t∈T, ∀ b∈C, Matches t b

def Direct (r : Motion d) : Prop :=
  ∀ e w, Inside e (r.wd w) → Inside (r.tag e) w

def wide : (d : Nat) → Sheet d
  | 0 => ()
  | d+1 => (none,wide d)

theorem letter_admits {x : Option Side} {u : Cut}
    (h : ¬∃ a, x=some (.one a)) (ht : admits u x=1) :
    admits u none=1 := by
  have s : ∀ y : Option Side, (¬∃ a, y=some (.one a)) → admits none y≠1 := by
    intro y; cases y with
    | none => decide
    | some t => cases t <;> rename_i a <;> revert a <;> decide
  cases u with
  | none => exact False.elim (s x h ht)
  | some a => rfl

theorem under_or_initial (e : Sheet (d+1)) :
    (∀ w, Inside e w → Inside (wide (d+1)) w) ∨
      ∃ r : Motion (d+1), Direct r ∧ ∃ a, (r.tag e).1=some (.one a) := by
  induction d with
  | zero =>
    by_cases h : ∃ a, e.1=some (.one a)
    · exact .inr ⟨still _,fun _ _ p => p,h⟩
    exact .inl (fun _ hw => ⟨letter_admits h hw.1,trivial⟩)
  | succ d ih =>
    by_cases h : ∃ a, e.1=some (.one a)
    · exact .inr ⟨still _,fun _ _ p => p,h⟩
    rcases ih e.2 with tail|⟨r,hr,a,ha⟩
    · exact .inl (fun _ hw => ⟨letter_admits h hw.1,tail _ hw.2⟩)
    refine .inr ⟨thenDo (behind r) (exchange d),?_,a,ha⟩
    intro t w hw
    have p := hr t.2 (w.1,w.2.2) hw.2
    exact ⟨p.1,hw.1,p.2⟩

end Ternary.Coot
