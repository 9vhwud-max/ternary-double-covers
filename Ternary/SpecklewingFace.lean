import Ternary.SpecklewingForeign

/-! Propagating a pin to a boundary plane. -/
namespace Ternary.Specklewing
open Lower Chart
set_option maxHeartbeats 5750000
set_option maxRecDepth 5756

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap

variable {a x m : Ink}

theorem uncovered (p : Pin L z i j k a)
    (h : Clean L [j,k,l] z l) (g : Clean L [i,k,l] z l)
    (sub : J ⊆ [j,k,l]) (x r : Ink) :
    Exposed L J (tile z i j k a x r) (if axis z k=some r then 0 else 2) := by
  refine ⟨p.edge _ _,?_⟩
  intro b hb t ht
  have hs := inside z i j k a x r
  have et := sub ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at et
  rcases et with rfl|rfl|rfl
  · exact clean_pair (p.firm.1 _ (by simp)) (by simp) hs hb
  · exact clean_pair (p.firm.1 _ (by simp)) (by simp) hs hb
  exact foreign_pair p h g hb

theorem centre_four (ij : i≠j) (ik : i≠k) (il : i≠l) {t : Ink}
    (z : Window d) (hl : axis z l=some t) (a x r : Ink) :
    tile (child z i a) j k l x r t = tile z i j k a x r := by
  have e : axis (child z i a) l=some t := by
    rw [child,axis_put_other _ _ _ _ il,hl]
  have q : child (child z i a) l t=child z i a := by
    change put (child z i a) l (some t)=_
    rw [←e,put_back]
  unfold tile
  rw [q]
  unfold child
  rw [put_comm _ i k _ _ ik,put_comm _ i j _ _ ij]

theorem centre_flip (kl : k≠l) (z : Window d) (j : Fin d) (x r t : Ink) :
    tile z j k l x r t=tile z j l k x t r := by
  unfold tile child
  rw [put_comm _ k l _ _ kl]

end Ternary.Specklewing
