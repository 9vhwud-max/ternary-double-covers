import Ternary.BerrypeckerInterpolate

/-! One contributing neighbour preserves its square in the signed operator. -/
namespace Ternary.Crowtit
open Lower Chart
set_option maxHeartbeats 3960000
set_option maxRecDepth 4096

open scoped Classical
open Hawkowl Torrentduck Shortwing Coalcrest
variable {d : Nat} {x y z : Window d} {s : Cut} {q : Window d}
theorem flip_ne (i : Fin 3) (u : Cut) : perm i u≠u := by
  cases u with
  | none => simp [perm]
  | some j => revert i j;decide +kernel

theorem absent (f : Window d → Int) (m : ∀ y, Step q z y → f y=0) :
    run q f z=0 := by
  rw [← on_zero q z]
  exact depends _ _ m

theorem single (f : Window d → Int) (e : Step q z y)
    (m : ∀ t, Step q z t → t≠y → f t=0) : run q f z*run q f z=f y*f y := by
  induction d with
  | zero => exact False.elim e
  | succ d ih =>
    obtain ⟨u,z⟩ := z
    obtain ⟨v,y⟩ := y
    obtain ⟨b,q⟩ := q
    rw [Step] at e
    rcases e with ⟨i,rfl,rfl,e⟩|⟨u0,e⟩
    · subst y
      have h := flip_ne i u
      have l : run q (fun t => f (u,t)) z=0 :=
        absent _ (fun t r => m (u,t) (.inr ⟨rfl,r⟩) (fun e => h (congrArg Prod.fst e.symm)))
      simp only [run,l,Int.mul_zero,Int.add_zero]
    subst v
    have w := ih (fun t => f (u,t)) e (fun t r a => m (u,t) (.inr ⟨rfl,r⟩) (fun r => a (congrArg Prod.snd r)))
    cases b with
    | none => exact w
    | some i =>
      have l := m (perm i u,z) (.inl ⟨i,rfl,rfl,rfl⟩) (fun e => flip_ne i u (congrArg Prod.fst e))
      simp only [run,l,Int.zero_add]
      have := sign_sq i u
      grind

end Ternary.Crowtit
