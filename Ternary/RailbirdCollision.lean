import Ternary.RailbirdRefund

/-! A necessary amount of joint rounding for deficient mixed covers. -/
namespace Ternary.Railbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear

variable {V : List (List (Box d))}

/-- No condition on the templates shared by the different groups. -/
theorem collision (h : Mixed V.flatten M) (e : Solid V)
    (s : ∀ C∈V, Bluethroat.Admissible C) :
    2^d+groups V≤V.flatten.length+M.length+spill V bit := by
  have := pooled h e
  have := refund e (fun _ m => all_twice h e m) s
  omega

theorem separate (h : Mixed V.flatten M) (e : Solid V)
    (s : ∀ C∈V, Bluethroat.Admissible C) (z : isolated V bit) :
    2^d+groups V≤V.flatten.length+M.length := by
  have g := collision h e s
  rwa [no_spill _ _ z,Nat.add_zero] at g

theorem component (h : Mixed A M) (s : ∀ C, Island A C → Bluethroat.ShortOrClique C) :
    ∃ V, A.Perm V.flatten ∧ Solid V ∧ (∀ C∈V, Island A C) ∧
      2^d+V.length≤A.length+M.length+spill V bit := by
  obtain ⟨V,p,e,r,k,q⟩ := Bluethroat.decomposition h s
  have u := collision q e k
  rw [←p.length_eq] at u
  have z : groups V=V.length := by
    unfold groups
    refine Eq.trans ?_ (Eq.trans (total_const V 1) (Nat.one_mul V.length))
    unfold total;apply congrArg List.sum
    apply List.map_congr_left
    exact fun C m => by simp [Greylag.live,(r C m).1]
  rw [z] at u
  exact ⟨V,p,e,r,u⟩

end Ternary.Railbird
