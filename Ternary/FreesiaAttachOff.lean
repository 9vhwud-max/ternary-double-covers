import Ternary.FreesiaTwinsTail

/-! Alignment holds even when head and tail entries coincide. -/
namespace Ternary.FreesiaAttach
open Cycle Lift
set_option maxHeartbeats 17240000
set_option maxRecDepth 17246

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPairs
open FreesiaScale
open FreesiaDraw
open FreesiaPaint
open FreesiaMajority
open FreesiaTable
open FreesiaVector
open FreesiaRecord
open FreesiaTwins
theorem off {f : InkAt α β} {x : List α} {P R : List α → Prop}
    {A : List (List α)} (hx : Fixed x P R f) (h : Aligned R (bundle f x) A)
    {a b : α} (ha : a ∈ x) (hb : b ∈ x)
    (same : signature f A a=signature f A b) :
    ∀ i ∈ ([a,b]::A).flatten, ∀ v ∈ paths ([a,b]::A),
      ∀ w ∈ paths ([a,b]::A), i ∉ v → i ∉ w → f v i=f w i := by
  intro i hi v hv w hw
  obtain ⟨p,hp,t,ht,rfl⟩ := paths_cons.mp hv
  obtain ⟨s,hs,u,hu,rfl⟩ := paths_cons.mp hw
  simp only [List.mem_cons,not_or]
  rintro ⟨up,mt⟩ ⟨us,mu⟩
  have sub := both ha hb
  rw [List.flatten_cons,List.mem_append] at hi
  rcases hi with hi|hi
  · have e := unique_head hi hp hs up us
    subst s
    exact hx.2 t (h.1 t ht) u (h.1 u hu) p (sub hp) i (sub hi)
  exact by_record h (sub hp) (sub hs) hi (same_record same hp hs) ht hu mt mu

end Ternary.FreesiaAttach
