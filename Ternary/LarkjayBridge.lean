import Ternary.LarkjayPath

/-! Single-coordinate rigidity on a whole fibre. -/
namespace Ternary.Larkjay
open Cycle Lift
set_option maxHeartbeats 7040000
set_option maxRecDepth 7046

open Rustywing (Hue)
open Marshjay
variable {d : Nat}

variable {α β : Type}

/-- Single-coordinate invariance implies invariance across a fibre. -/
theorem bridge (F : (Fin d → α) → β) (E : Fin d → Prop)
    (h : ∀ i, E i → ∀ x a b, F (put x i a)=F (put x i b))
    {x y : Fin d → α} (e : ∀ i, ¬E i → x i=y i) :
    F x=F y := by
  have p : ∀ n, n≤d → F (path x y n)=F x := by
    intro n
    induction n with
    | zero =>
      intro _
      have z : path x y 0=x := by funext i; simp [path]
      rw [z]
    | succ n ih =>
      intro k
      rw [step x y (show n<d by omega),←ih (by omega)]
      let i : Fin d := ⟨n,k⟩
      by_cases v : E i
      · exact (h i v _ _ ((path x y n) i)).trans (by rw [same])
      have g : y i=path x y n i := by rw [←e i v]; simp [path,i]
      change F (put _ i (y i)) = _
      rw [g,same]
  have r : path x y d=y := by funext i; simp [path,i.isLt]
  rw [←p d (Nat.le_refl _),r]

theorem everywhere (F : (Fin d → α) → β)
    (h : ∀ i x a b, F (put x i a)=F (put x i b))
    (x y : Fin d → α) : F x=F y :=
  bridge F (fun _ => True) (fun i _ => h i) (fun _ n => (n trivial).elim)

end Ternary.Larkjay
