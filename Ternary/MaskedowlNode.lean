import Ternary.MaskedowlLabels

/-! A node with one copy of the child in each branch. -/
namespace Ternary.Maskedowl
open Cycle Lift
set_option maxHeartbeats 6390000
set_option maxRecDepth 6396

open Palehead Greyshrike Helmetbird
variable {d t : Nat}

def used (P : Pack d) (z : Site t) (l r : P.Key) : List (Site t × P.Key × P.Key) :=
  if gate z then
    (nextSite z,l,r) ::
    (grid [z,nextSite z] (P.extras l) [r] ++
     grid [z,nextSite z] [l] (P.extras r))
  else []

def node (h t : Nat) (P : Pack d) : Pack (d+d+t) where
  Key := Site t × P.Key × P.Key
  keys := grid (sites t) P.keys P.keys
  box := fun x => trio (face x.1) (P.box x.2.1) (P.box x.2.2)
  extras := fun x => used P x.1 x.2.1 x.2.2
  score := fun x => if gate x.1 then 1+P.score x.2.1+P.score x.2.2 else 0
  fst := fun x => 2^h*(x.1.2%2) + (P.fst x.2.1 + P.fst x.2.2)
  snd := fun x => 2*(P.snd x.2.1 + P.snd x.2.2) + (P.fst x.2.2 % 2^h)

theorem amount (h t : Nat) (P : Pack d) (v : Valid P) :
    (node h t P).keys.length = 2^(d+d+t) :=
  width (sites t) P.keys (area t) v.size

theorem tiled (h t : Nat) (P : Pack d) (v : Valid P) (x : Point (d+d+t)) :
    tally ((node h t P).keys.map (node h t P).box) x = 1 :=
  triple_cover face P.box (sites t) P.keys tiles v.tiles x

theorem images (h : Nat) (P : Pack d) (z : Site t) (l r : P.Key)
    (a : gate z = true) :
    (used P z l r).map (node h t P).box =
    bill (face z) (face (nextSite z)) (P.box l) (P.box r)
      ((P.extras l).map P.box) ((P.extras r).map P.box) := by
  have i := box_map face P.box [z,nextSite z] (P.extras l) [r]
  have j := box_map face P.box [z,nextSite z] [l] (P.extras r)
  simp only [List.map_cons,List.map_nil] at i j
  change (used P z l r).map
      (fun x => trio (face x.1) (P.box x.2.1) (P.box x.2.2)) = _
  rw [used,ite_eq_left a,List.map_cons,List.map_append,i,j] <;> rfl

theorem continuations (h t : Nat) (P : Pack d) (v : Valid P) :
    ∀ x ∈ (node h t P).keys, ready (node h t P) x := by
  change ∀ x ∈ grid (sites t) P.keys P.keys, _
  rintro ⟨z,l,r⟩ e
  have ⟨u,w,y⟩ := grid_mem.mp e
  change Works (trio (face z) (P.box l) (P.box r))
    ((used P z l r).map (node h t P).box) (if gate z then 1+P.score l+P.score r else 0)
  cases a : gate z with
  | false =>
    simp only [used,a,Bool.false_eq_true,↓reduceIte]
    exact idle _
  | true =>
    rw [images h P z l r a]
    exact joined (valid_move u a).2 (v.continuation l w) (v.continuation r y)

end Ternary.Maskedowl
