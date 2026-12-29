import Ternary.TropicfinchOrders

/-! The last required middle-colour change records a one-graph final leg. -/
namespace Ternary.Honeybuzzard
open Lower Chart
set_option maxHeartbeats 5270000
set_option maxRecDepth 5276

open Joint Gannet Nightjar
open scoped Classical
variable {d k : Nat} {r : Point d} {m : Word Bool d} {i j : Fin d}
variable {a b : Item d} {L : List (Item d)} {α : Type}
open Skylarkfinch Crimsonchat Hawkeagle Graywing Quelea Whiteface Forestfinch
variable {v w : Fin 3}
open Antbird
open Dovesong
open Verdin
open Fourspot
open Flyrobin
open Pettybird
open Mountainwren
open Helmetbill
variable {u : Fin 3} {A B : Tail i → Prop}
open Thickknee
open Tropicfinch

def JointEdge (L : List (Item d)) (i : Fin d) (v w u : Fin 3) (a b : Tail i) :=
  Edge L i v w a b ∨ Edge L i w u a b

theorem source {b : Bool} {c : Tail i} (g : Reach L i v w u b c) :
    ∃ s, tone L i v s < 0 ∧ Walk (rows L i) (JointEdge L i v w u) s c := by
  induction g with
  | seed h e => exact ⟨_,e,.stay h⟩
  | lower _ h e ih =>
    obtain ⟨s,hs,hx⟩ := ih
    exact ⟨s,hs,.step hx h (Or.inl e)⟩
  | up _ _ ih => exact ih
  | upper _ h e ih =>
    obtain ⟨s,hs,hx⟩ := ih
    exact ⟨s,hs,.step hx h (Or.inr e)⟩
  | down _ ih => exact ih

theorem last_rise {b : Bool} {c : Tail i} (g : Reach L i v w u b c) :
    b = true → ∃ m, Reach L i v w u false m ∧ tone L i w m < 0 ∧
      Walk (rows L i) (Edge L i w u) m c := by
  induction g with
  | seed _ _ => intro h; contradiction
  | lower _ _ _ _ => intro h; contradiction
  | up h e _ => exact fun _ => ⟨_,h,e,.stay (actual h)⟩
  | upper _ h e ih =>
    obtain ⟨s,hs,hh,hx⟩ := ih rfl
    exact fun _ => ⟨s,hs,hh,.step hx h e⟩
  | down _ _ => intro h; contradiction

theorem joint {D M : List (Box d)} (h : DawnMix.Mixed D M) (hf : Below d)
    (hl : D.length + M.length < 2^d) (i : Fin d) (v w u : Fin 3) :
    ∃ a b c, tone (tag D M) i v a < 0 ∧ tone (tag D M) i w b < 0 ∧
      tone (tag D M) i u c < 0 ∧
      Walk (rows (tag D M) i) (JointEdge (tag D M) i v w u) a b ∧
      Walk (rows (tag D M) i) (Edge (tag D M) i w u) b c := by
  have hx : (tag D M).length < 2^d := by rw [tag_len];exact hl
  obtain ⟨c,g,hc⟩ := every_order (tag_covers h) hf hx i v w u
  obtain ⟨b,hr,hb,hy⟩ := last_rise g rfl
  obtain ⟨a,ha,hz⟩ := source hr
  exact ⟨a,b,c,ha,hb,hc,hz,hy⟩

end Ternary.Honeybuzzard
