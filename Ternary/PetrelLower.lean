import Ternary.PetrelRows

/-! Joint cost of the point-free cut and its two unit-direction neighbours. -/
namespace Ternary.Petrel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora Myrtle Hazel

variable {d : Nat} {L : List (Box d)} {s r i j k : Fin d} {v w : Z}

open Ibis

variable {A : List (Box 6)} {B : List (Box 5)}
variable {u₀ r₀ s₀ : Fin 6}


theorem joint {D E : List (Box 5)} (h : Double B) (p : Double D) (q : Double E)
    (a : C B 0=0) (d : C D 0=2) (e : C E 0=2)
    (x : C B 1=3+2*C D 1) (y : C E 1=C D 1) (z : C D 1%2=0)
    (u : ∀ j, Xi D j≤1) (v : ∀ j, Xi E j≤1) :
    102≤price B+price D+price E ∧ 81≤premium B+premium D+premium E := by
  have g := free h a
  have w := paid p d
  have r := paid q e
  have l := simple p d u; have m := simple q e v
  unfold price premium at *
  by_cases c : C D 1=0
  · have := g.2.2.2 (by omega); have := w.1 c; have := r.1 (by omega); omega
  by_cases b : C D 1=2
  · have := g.2.2.1 (by omega); have := l.1 b; have := m.1 (by omega); omega
  by_cases s : C D 1=4
  · have := l.2 s; have := m.2 (by omega); omega
  omega

theorem Fork.lower_row (F : Fork A r₀ s₀) :
    102≤lineSum A price r₀ ∧ 81≤lineSum A premium r₀ := by
  obtain ⟨v,w,u,a,b,c,z,d,e,x,y,t,m,n⟩ := F.lower
  have p := F.unit w d m
  have q := F.unit u e n
  have k (v) : first A r₀ v=C (restrictList A r₀ v) 1 := sumY A r₀ v
  rw [Harrier.src] at z d e
  simp only [k] at x y t
  unfold lineSum
  rw [perm3 _ a b c,perm3 _ a b c]
  exact joint (restrict_double F.double r₀ v) (restrict_double F.double r₀ w)
    (restrict_double F.double r₀ u) z d e x y t p q

end Ternary.Petrel
