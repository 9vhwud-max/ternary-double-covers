import Ternary.TagCoreCompare

/-! Stability under arbitrary coordinate restrictions. -/
namespace Ternary.TagCore
open Cycle Lift
set_option maxHeartbeats 7640000
set_option maxRecDepth 7646

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord)
open Rainjay (alt away alternatives)
open Snowjay (word)
open Marshjay (Colors)
open Chart (axis shrink restrictList restrict_double)
variable {d : Nat}
open Suncrest (old Full absent label)
open Rushjay (Cap)
open Suncrest (source)

theorem descend {L : List (Box (d+1))} (h : CoreCap L)
    (i : Fin (d+1)) (x : Hue) : CoreCap (restrictList L i x) := by
  intro j p t
  obtain ⟨u,v,f⟩ := h _ (Suncrest.lift p) t
  refine ⟨cut u i,cut v i,?_⟩
  intro b m e
  obtain ⟨c,s,rfl⟩ := source m
  rw [label] at e
  rcases f c s e with m|m
  · exact Or.inl (restricts m i x)
  exact Or.inr (restricts m i x)

theorem recover {L : List (Box d)} (h : CoreCap L) (p : ∀ i, Full L i) : Cap L := by
  intro i a
  obtain ⟨u,v,t⟩ := h _ (p i) a
  refine ⟨u,v,?_⟩
  intro c m q
  exact (t c m q).imp (same p) (same p)

theorem endpoint {L : List (Box d)} (h : CoreCap L) (p : ∀ i, Full L i)
    (c : Double L) : 2^d<L.length :=
  Acornjay.strict (recover h p) c

end Ternary.TagCore
