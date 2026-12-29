import Ternary.FieldfareRemoval

/-! If strict root deficits are impossible, every point rectangle in a full obstruction contains a high point. -/
namespace Ternary.Fieldfare
open Lower Chart
set_option maxHeartbeats 3190000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
theorem smaller (a : Goldeneye.Alarm p) (f : Goldeneye.Full p) (r : Flat p c) :
    Goldeneye.Alarm (subtract p c) ∧ subtract p c []<2^n := by
  have u := drop a.rules r
  have := a.root
  have l : subtract p c []<2^n := by omega
  refine ⟨⟨a.pos,regular a.rules r,by omega,?_,?_,fun e => (Nat.ne_of_lt l e).elim⟩,l⟩
  · intro i v
    have := f.first i v
    have := bound c [(i,some v)]
    unfold subtract;omega
  intro X s w b
  have := f.costs s w b
  have := bound c X
  unfold subtract;omega

theorem force (a : Goldeneye.Alarm p) (f : Goldeneye.Full p)
    (w : ∀ q : Crane.Cuts n → Nat, Goldeneye.Alarm q → q []=2^n) :
    ∀ c : Fin n → Fin 3, ∃ X : Crane.Cuts n, Valid X ∧ X.length=n ∧
      unitBox c X=1 ∧ 2≤p X := by
  intro c
  apply Classical.byContradiction
  intro z
  have r : Flat p c := by
    intro X s y t
    have b : ¬Trogon.Starred X := by intro u;rw [stars c u] at t;contradiction
    have non : X≠[] := by
      intro e
      have := a.pos
      rw [e,List.length_nil] at y;omega
    have := f.costs s non b
    rw [y,Nat.sub_self,Nat.pow_zero] at this
    have g : ¬2≤p X := fun e => z ⟨X,s,y,t,e⟩
    omega
  obtain ⟨v,t⟩ := smaller a f r
  exact (Nat.ne_of_lt t) (w _ v)

end Ternary.Fieldfare
