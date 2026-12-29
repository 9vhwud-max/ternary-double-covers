import Ternary.ThickkneeNested

/-! Boolean implications certify a balanced nonnegative selection on all actual tails. -/
namespace Ternary.Thickknee
open Lower Chart
set_option maxHeartbeats 5250000
set_option maxRecDepth 5256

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

/-- Boolean implications for two nested simultaneous switches. -/
structure Plan (L : List (Item d)) (i : Fin d) (v w u : Fin 3) (A B : Tail i → Prop) : Prop where
  lower : Region L i v w A
  upper : Region L i w u B
  down : ∀ c ∈ rows L i, B c → A c
  enter : ∀ c ∈ rows L i, tone L i v c < 0 → A c
  rise : ∀ c ∈ rows L i, A c → tone L i w c < 0 → B c
  stop : ∀ c ∈ rows L i, B c → 0 ≤ tone L i u c

theorem protect (hp : Plan L i v w u A B) (c) (hc : c ∈ rows L i) :
    0 ≤ tone L i (dual v w u A B c) c := by
  unfold dual
  split
  · next he => exact hp.stop c hc he
  · next he =>
      split
      · next ht => exact Int.le_of_not_gt (fun e => he (hp.rise c hc ht e))
      · next ht => exact Int.le_of_not_gt (fun e => ht (hp.enter c hc e))

theorem sufficient (h : Covers L) (hf : Below d)
    (hp : Plan L i v w u A B) : 2^d ≤ L.length :=
  switch h hf i _ (nested h hp.lower hp.upper hp.down) (protect hp)

end Ternary.Thickknee
