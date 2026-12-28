import Ternary.OilbirdOrder

/-! Why the third label must not be converted prematurely. -/
namespace Ternary.Oilbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def xRed : Sheet 3 := (some (.one 0),none,none,())
def xGreen : Sheet 3 := (none,some (.one 0),none,())
def xBlue : Sheet 3 := (none,none,some (.one 0),())
def RGB : List (Sheet 3) := [xRed,xGreen,xBlue]

def diag (s : Side) : Box 3 := (s,s,s,())
def inks : List (Box 3) :=
  [diag (.one 0),diag (.one 1),diag (.one 2),diag (.omitOne 0)]

def accepts (e : Sheet 3) (w : Window 3) :=
  admits w.1 e.1 * admits w.2.1 e.2.1 * admits w.2.2.1 e.2.2.1

theorem accepts_inside (e : Sheet 3) (w : Window 3) (h : accepts e w=1) :
    Inside e w := by
  unfold accepts at h
  rcases admits_bit w.1 e.1 with a|a
  · simp [a] at h
  rcases admits_bit w.2.1 e.2.1 with b|b
  · simp [b] at h
  exact ⟨a,b,by simpa [a,b] using h,trivial⟩

theorem complete_inks (w : Window 3) :
    accepts xRed w=1 ∨ accepts xGreen w=1 ∨ accepts xBlue w=1 ∨ total inks (mark w) ≠ 0 := by
  obtain ⟨a,b,c,⟨⟩⟩ := w
  cases a <;> cases b <;> cases c <;>
    decide +revert +kernel

theorem full_rgb : Filled [] inks RGB := by
  intro w
  rcases complete_inks w with h|h|h|h
  · exact .inl ⟨_,by simp [RGB],accepts_inside xRed w h⟩
  · exact .inl ⟨_,by simp [RGB],accepts_inside xGreen w h⟩
  · exact .inl ⟨_,by simp [RGB],accepts_inside xBlue w h⟩
  exact .inr (.inr h)

theorem all_warm : ¬Bound (triple true xRed true xGreen true xBlue) := by
  intro h
  have g : ∀ e∈RGB, triple true xRed true xGreen true xBlue true e := by simp [RGB,triple]
  have p := h (by simp [Solid]) (by simp [Cold]) g full_rgb
  exact (by decide +kernel : ¬(2^3+groups ([] : List (List (Box 3))) ≤
    Greylag.size [] inks+RGB.length)) p

end Ternary.Oilbird
