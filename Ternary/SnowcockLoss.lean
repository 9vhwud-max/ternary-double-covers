import Ternary.SnowcockRectangle

/-! All monotone root reductions with unit point losses remove exactly one binary rectangle. -/
namespace Ternary.Snowcock
open Lower Chart
set_option maxHeartbeats 3200000
set_option maxRecDepth 4096

open Greylag Rosella Rufous Cisticola Songlark
variable {n : Nat} {p : Crane.Cuts n → Nat} {X Y : Crane.Cuts n} {i : Fin n}
variable {c : Fin n → Fin 3}
open Fieldfare
variable {q : Crane.Cuts n → Nat} {u : Cut}
open Seabird

theorem order {X : Crane.Cuts n} (a : Divides p) (b : Divides q)
    (z : ∀ Y : Crane.Cuts n, Valid Y → Y.length=n → q Y≤p Y)
    (s : Valid X) : q X≤p X := by
  have v := length_le s
  by_cases t : X.length=n
  · exact z X s t
  obtain ⟨j,e⟩ := can_grow (X:=X) (by omega)
  have m := four_mono (fun v => order a b z (valid_more s e v))
  rw [a s e,b s e] at m;omega
termination_by n-X.length
decreasing_by simp only [List.length_cons];omega

theorem loss (a : Twite.Regular p) (b : Twite.Regular q)
    (z : ∀ X : Crane.Cuts n, Valid X → X.length=n → q X≤p X)
    (h : Boundary p q) (y : Points p q) (e : q []<p []) :
    Unit (fun X => p X-q X) := by
  have u {X : Crane.Cuts n} (s : Valid X) := order a.all b.all z s
  constructor
  · have := Seabird.root a b h y;omega
  · intro X Y r
    rw [a.same r,b.same r]
  · intro X s r
    have := starred a b h s r;omega
  · intro X s
    have := Seabird.compare a b h y s;omega
  intro X i s f
  have m (v : Cut) := u (valid_more s f v)
  have := m none;have := m (some 0);have := m (some 1);have := m (some 2)
  have := u s;have := a.all s f;have := b.all s f
  simp only [Greylag.four] at *
  omega

theorem monotone (a : Twite.Regular p) (b : Twite.Regular q)
    (z : ∀ X : Crane.Cuts n, Valid X → X.length=n → q X≤p X)
    (h : Boundary p q) (y : Points p q) (e : q []<p []) :
    ∃ c : Fin n → Fin 3, ∀ X : Crane.Cuts n, Valid X → p X=q X+unitBox c X := by
  obtain ⟨c,m⟩ := rectangle (loss a b z h y e)
  refine ⟨c,?_⟩
  intro X s
  have t := order a.all b.all z s
  have := m X s
  omega

end Ternary.Snowcock
