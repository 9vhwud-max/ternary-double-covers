import Ternary.PlumetailSparse

/-! Charge an exterior row only for loss of a pin or for incoherence. -/
namespace Ternary.Plumetail
open Lower Chart
set_option maxHeartbeats 3900000
set_option maxRecDepth 4096

open scoped Classical
open Torrentduck Shortwing Coalcrest Hawkowl
variable {d : Nat} {x y : Window d} {q : Window d}
variable {G E R : Window d → Prop}
def Coherent (q : Window d) (G E R : Window d → Prop) : Prop :=
  ∀ z, ¬E z → ∀ x y, Near q z x → Near q z y → G x → G y → R x → R y

theorem reach_agrees (a : ∀ z, G z → ¬E z) (r : Coherent q G E R) :
    Agrees q G E (Reach q G E R) := by
  intro z b y h u
  constructor
  · rintro ⟨_,x,m,v,w⟩
    exact ⟨b,y,.inr h,u,r y (a y u) x y m (.inl rfl) v u w⟩
  rintro ⟨_,x,m,v,w⟩
  exact reach_here a u (r z b x y m (.inr h) v u w)

theorem sparse_cost (q : Window d) (a : ∀ z, G z → ¬E z)
    (b : ∀ x, G x → ∃ R, R x ∧ Pin q (Reach q G E R) ∧ Coherent q G E R) :
    census 1 1 (ind G)≤census 1 1 (ind E) := by
  apply sparse_boundary q
  intro x u
  obtain ⟨R,h,k,r⟩ := b _ u
  exact ⟨_,reach_here a u h,k,reach_agrees a r⟩

end Ternary.Plumetail
