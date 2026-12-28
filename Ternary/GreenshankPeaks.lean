import Ternary.GreenshankFlags

/-! Simultaneous prices at independently selected points. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {A : List (List (Box d))} {V : List (List (Box (d+1)))}

/-- All the point choices in distinct groups are simultaneous. -/
theorem independent (p : ∀ C∈A, Pure C) (r : regular A) (t : Test A M 1) :
    2^d + live A.flatten + total A height ≤ Greylag.size A M + 1 := by
  induction d with
  | zero =>
    have f := flag_le A
    have h := base_price A r
    rw [Nat.pow_zero,Greylag.size]
    omega
  | succ d ih =>
    by_cases e : A.flatten=[]
    · have a := induction_bound A M 1 (by decide) r t
      rw [nil_heights e,e,show live ([] : List (Box (d+1)))=0 from rfl]
      omega
    have h (v : Fin 3) := ih (M:=crop (some v) M) (pure_lists p (some v))
      (regular_children r (some v)) (by simpa [policy] using inherit_test r t (some v))
    have b := inherit_test r t none
    simp only [policy,ite_true] at b
    have c := induction_bound _ _ _ (toll_small A) (regular_children r none) b
    have x := h 0
    have y := h 1
    have z := h 2
    have f := flat_toll A
    have g := height_push r
    have w := step_cost A M
    have m : live A.flatten=1 := ite_eq_right (fun z => e (List.length_eq_zero_iff.mp z))
    obtain ⟨j,k⟩ := free_drop p
    simp only [Greylag.four] at f g w
    rw [Nat.pow_succ]
    omega

theorem peaks (p : ∀ C∈A, Pure C) (e : ∀ C∈A, Even C)
    (t : Test A M 1) (a : A.flatten≠[]) :
    2^d + total A height ≤ Greylag.size A M := by
  have r : regular A := fun C hc =>
    ⟨e _ hc,stair_ready (fun b hb => pure_stair (p _ hc b hb))⟩
  have k := independent p r t
  have g : live A.flatten=1 := ite_eq_right (fun z => a (List.length_eq_zero_iff.mp z))
  omega

end Ternary.Greenshank
