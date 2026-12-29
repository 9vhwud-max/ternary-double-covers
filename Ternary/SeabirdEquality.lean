import Ternary.SeabirdWarm

/-! The tight case branches twice for every next coordinate. -/
namespace Ternary.Seabird
open Lower Chart
set_option maxHeartbeats 3170000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p q : Crane.Cuts n → Nat} {X : Crane.Cuts n}
theorem pick (r s : Fin 3 → Nat) {b c : Nat}
    (h : ∀ v, r v≤s v+1) (t : b≤c)
    (z : r 0+r 1+r 2+b=s 0+s 1+s 2+c+2) :
    c≤b+1 ∧ ∃ u v, u≠v ∧ r u=s u+1 ∧ r v=s v+1 := by
  have := h 0;have := h 1;have := h 2
  refine ⟨by omega,?_⟩
  by_cases a : r 0=s 0+1
  · by_cases w : r 1=s 1+1
    · exact ⟨0,1,by decide,a,w⟩
    exact ⟨0,2,by decide,a,by omega⟩
  exact ⟨1,2,by decide,by omega,by omega⟩

theorem equality (a : Twite.Regular p) (b : Twite.Regular q) (h : Boundary p q)
    (t : Points p q) (s : Valid X) (e : p X=q X+1) {i : Fin n} (f : Free X i) :
    q ((i,none)::X)≤p ((i,none)::X)+1 ∧ ∃ u v : Fin 3, u≠v ∧
       p ((i,some u)::X)=q ((i,some u)::X)+1 ∧
       p ((i,some v)::X)=q ((i,some v)::X)+1 := by
  have y := starred a b h (valid_more s f none) ⟨i,List.mem_cons_self⟩
  refine pick (fun v => p ((i,some v)::X)) (fun v => q ((i,some v)::X))
    (fun v => compare a b h t (valid_more s f (some v))) y ?_
  have := a.all s f;have := b.all s f
  simp only [Greylag.four] at *
  omega

end Ternary.Seabird
