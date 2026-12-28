import Ternary.RosefinchLeast

/-! A parity tiling cannot have only panels at or above their box budgets. -/
namespace Ternary.Rosefinch
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {b c : Box j} {r t : Box (j+1)}

def points (A : List (List (Box j))) (M : List (Box j)) (w : Window j) :=
  total A (fun L => bit L w)+total M (mark w)

theorem no_match (h : ∀ w, points A M w=1)
    {L} (m : L∈A) (g : Panel L) (p : Twice L)
    (x : b∈L) (y : c∈M) : ¬Same b c := by
  intro z
  obtain ⟨w,f,t⟩ := cross z
  have := top (fun C => bit C w) m
  have := top (mark w) y
  have := panel_mark g p x f
  have e := h w
  unfold points at e
  omega

/-- Even without a physical mixed equation, a tiling with a nonempty
panel has a strictly underweight panel. -/
theorem underweight (h : ∀ w, points A M w=1)
    (g : ∀ L∈A, Panel L) (p : ∀ L∈A, Twice L) (x : A.flatten≠[]) :
    ∃ L∈A, CometCore.weight L < 2^j*L.length := by
  obtain ⟨b,hb,q⟩ := least x
  obtain ⟨L,m,f⟩ := List.mem_flatten.mp hb
  have u := add_nonpos (b:=b) M (fun c w => mark w c) (by
    intro c hm
    rw [mask,ite_eq_right (no_match h m (g L m) (p L m) f hm)];omega)
  change coeff b (fun w => total M (mark w))≤0 at u
  apply Classical.byContradiction
  intro a
  have v := add_nonpos (b:=b) A bit (by
    intro D hd
    exact no_rise (g D hd) (p D hd) (Nat.le_of_not_gt (fun k => a ⟨_,hd,k⟩))
      (fun c hc => q _ (List.mem_flatten.mpr ⟨D,hd,hc⟩)))
  have e := congrArg (coeff b) (funext h)
  unfold points at e
  rw [coeff_add,coeff_unit] at e
  have := Nat.two_pow_pos j
  omega

end Ternary.Rosefinch
