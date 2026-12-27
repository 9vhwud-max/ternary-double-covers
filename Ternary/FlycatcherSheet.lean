import Ternary.EuphoniaBound
import Ternary.GreylagStrict

/-! Rectangular exceptions with two- and three-position sides. -/
namespace Ternary.Flycatcher
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

/-- A fixed slot permits the two cuts marking its side; a free slot
permits the three letter cuts. -/
def Sheet : Nat → Type
  | 0 => Unit
  | j+1 => Option Side × Sheet j

def admits (u : Cut) : Option Side → Nat
  | some s => shows u s
  | none => if u=none then 0 else 1

def Inside : {j : Nat} → Sheet j → Window j → Prop
  | 0, _, _ => True
  | _+1, e, w => admits w.1 e.1=1 ∧ Inside e.2 w.2

def Omit (R : List (Sheet j)) (w : Window j) := ∃ e∈R, Inside e w

def Compact (R : List (Sheet (j+1))) :=
  ∀ e∈R, ∀ f∈R, e.1=none → f.1=none → e.2=f.2

def cutSheets (u : Cut) : List (Sheet (j+1)) → List (Sheet j)
  | [] => []
  | e::R => if admits u e.1=1 then e.2::cutSheets u R else cutSheets u R

theorem admits_bit (u : Cut) (s : Option Side) : admits u s=0 ∨ admits u s=1 := by
  cases s with
  | some t => simp only [admits,shows]; omega
  | none => cases u <;> simp [admits]

theorem admits_total (s : Option Side) :
    Greylag.four (fun u => admits u s) = 2+(if s=none then 1 else 0) := by
  cases s with
  | some t => exact faces t
  | none => rfl

theorem cut_mem {u : Cut} {R : List (Sheet (j+1))} {f : Sheet j} :
    f∈cutSheets u R ↔ ∃ e∈R, admits u e.1=1 ∧ e.2=f := by
  induction R with
  | nil => simp [cutSheets]
  | cons e R ih =>
    by_cases h : admits u e.1=1 <;> simp [cutSheets,h,ih] <;> grind

theorem lower_omit {u : Cut} {R : List (Sheet (j+1))} {w : Window j}
    (h : Omit R (u,w)) : Omit (cutSheets u R) w := by
  obtain ⟨e,he,hu,hw⟩ := h
  exact ⟨e.2,cut_mem.mpr ⟨e,he,hu,rfl⟩,hw⟩

def extra (e : Sheet (j+1)) := if e.1=none then 1 else 0

theorem sheet_total (R : List (Sheet (j+1))) :
    Greylag.four (fun u => (cutSheets u R).length) = 2*R.length+total R extra := by
  induction R with
  | nil => rfl
  | cons e R ih =>
    have h (u : Cut) : (cutSheets u (e::R)).length =
        admits u e.1+(cutSheets u R).length := by
      rcases admits_bit u e.1 with a|a <;> simp [cutSheets,a,Nat.add_comm]
    simp only [h,four_add,admits_total,ih,total_cons,extra,List.length_cons]
    omega

end Ternary.Flycatcher
