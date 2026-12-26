import Ternary.GreylagCrop

/-! A one-step exception for point tests. -/
namespace Ternary.Greylag
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar
variable {j d : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}

variable {B : List (Box (j+1))}

theorem flat_carry (h : Even B) (hf : flat B) (w : Window j) :
    carry B w%2=0 := by
  cases B with
  | nil => rfl
  | cons a A =>
    obtain ⟨x,hx⟩ : ∃ x, overlap (some x) a.1=isPair a.1 := by
      cases a.1 <;> rename_i y <;> revert y <;> decide
    have he : carry (a::A) w=total (a::A) (vol (d:=j+1) (some x,w)) := by
      unfold carry total
      apply congrArg List.sum
      apply List.map_congr_left
      intro b hb
      change isPair b.1 * vol w b.2 = overlap (some x) b.1 * vol w b.2
      rw [hf b hb a List.mem_cons_self,hx]
    rw [he]
    exact h _

theorem bit_crop (u : Cut) (w : Window j)
    (hg : u=none → carry B w%2=0) :
    bit B (u,w)=bit (crop u B) w := by
  unfold bit
  rw [crop_total]
  split
  · next e => have := hg e;omega
  · omega

/-- A carry at a star can only affect the residual point tests.
The same condition must hold under all preceding cuts. -/
def Ready : {j : Nat} → List (Box j) → Prop
  | 0, _ => True
  | _+1, C => (∀ w, 0<Fulmar.stars w → carry C w%2=0) ∧ ∀ u, Ready (crop u C)

def Sound (L : List (Box j)) := Even L ∧ Ready L

theorem sound_crop (h : Sound B) (u : Cut) : Sound (crop u B) :=
  ⟨even_crop h.1 u,h.2.2 u⟩

theorem carry_zero (h : Sound B) (w : Window j) (hw : 0<Fulmar.stars w) :
    carry B w%2=0 := h.2.1 w hw

theorem sound_nil (j : Nat) : Sound ([] : List (Box j)) := by
  induction j with
  | zero => exact ⟨fun _ => rfl,trivial⟩
  | succ j ih => exact ⟨fun _ => rfl,(fun _ _ => rfl),fun _ => ih.2⟩

end Ternary.Greylag
