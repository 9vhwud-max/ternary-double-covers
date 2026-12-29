import Ternary.ThickkneePlan

/-! Define finite reachability by actual steps in a two-layer implication graph. -/
namespace Ternary.Tropicfinch
open Lower Chart
set_option maxHeartbeats 5260000
set_option maxRecDepth 5266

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

/-- Reachability in the two-layer implication graph. False is the lower layer. -/
inductive Reach (L : List (Item d)) (i : Fin d) (v w u : Fin 3) :
    Bool → Tail i → Prop
  | seed {c} : c ∈ rows L i → tone L i v c < 0 → Reach L i v w u false c
  | lower {c t} : Reach L i v w u false c → t ∈ rows L i → Edge L i v w c t →
      Reach L i v w u false t
  | up {c} : Reach L i v w u false c → tone L i w c < 0 → Reach L i v w u true c
  | upper {c t} : Reach L i v w u true c → t ∈ rows L i → Edge L i w u c t →
      Reach L i v w u true t
  | down {c} : Reach L i v w u true c → Reach L i v w u false c

def Blocked (L : List (Item d)) (i : Fin d) (v w u : Fin 3) :=
  ∃ c, Reach L i v w u true c ∧ tone L i u c < 0

theorem actual {b : Bool} {c : Tail i} (hr : Reach L i v w u b c) :
    c ∈ rows L i := by
  induction hr with
  | seed h _ => exact h
  | lower _ h _ _ => exact h
  | up _ _ ih => exact ih
  | upper _ h _ _ => exact h
  | down _ ih => exact ih

theorem build (hn : ¬Blocked L i v w u) :
    Plan L i v w u (Reach L i v w u false) (Reach L i v w u true) where
  lower := fun _ _ _ ht hx he => .lower hx ht he
  upper := fun _ _ _ ht hx he => .upper hx ht he
  down := fun _ _ hx => .down hx
  enter := fun _ hc hn => .seed hc hn
  rise := fun _ _ hx ht => .up hx ht
  stop := fun c _ hx => Int.le_of_not_gt fun he => hn ⟨c,hx,he⟩

end Ternary.Tropicfinch
