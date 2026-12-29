import Ternary.TropicfinchReach

/-! The exact decision criterion for nested trades and a path required at every ordering. -/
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

theorem propagated (hp : Plan L i v w u A B) {b : Bool} {c : Tail i}
    (hr : Reach L i v w u b c) :
    (if b then B c else A c) := by
  induction hr with
  | seed h e => exact hp.enter _ h e
  | lower g h e ih => exact hp.lower _ (actual g) _ h ih e
  | up g e ih => exact hp.rise _ (actual g) ih e
  | upper g h e ih => exact hp.upper _ (actual g) _ h ih e
  | down g ih => exact hp.down _ (actual g) ih

theorem graph_test (L : List (Item d)) (i : Fin d) (v w u : Fin 3) :
    (∃ A B, Plan L i v w u A B) ↔ ¬Blocked L i v w u := by
  constructor
  · rintro ⟨_,_,hp⟩ ⟨c,g,e⟩
    have hi := hp.stop c (actual g) (propagated hp g)
    omega
  exact fun hn => ⟨_,_,build hn⟩

theorem every_order (h : Covers L) (hf : Below d) (hl : L.length < 2^d)
    (i : Fin d) (v w u : Fin 3) : Blocked L i v w u := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_lt_of_le (sufficient h hf (build hn)) hl

theorem ordinary_test {D : List (Box d)} (h : Double D) (hf : Below d)
    (i : Fin d) (hn : ¬Blocked (tag D []) i v w u) :
    2^d ≤ D.length := by
  have hm : DawnMix.Mixed D [] := by
    intro p
    have hp := h p
    change tally D p + 2*0 = 2
    omega
  have ht := sufficient (tag_covers hm) hf (build hn)
  simpa only [tag_len,List.length_nil,Nat.add_zero] using ht

end Ternary.Tropicfinch
