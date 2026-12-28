import Ternary.GreenshankSeparate

/-! Signed mark prices and an exceptional pair colour at each cut. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

/-- All but one pair colour are required to have pure tails.
The exceptional colour is shared at each depth, not across depths. -/
def Clean : {d : Nat} → List (Box d) → Prop
  | 0, _ => True
  | _+1, B =>
      (∃ v, ∀ b∈B, ∀ i, b.1=.omitOne i → i≠v → AllPair b.2) ∧
      ∀ u, Clean (crop u B)

def Full (L : List (Box d)) := ∃ b∈L, AllPair b

def Three (B : List (Box (d+1))) :=
  ∀ i, ∃ b∈B, b.1=.omitOne i

def hits (L : List (Box d)) (w : Window d) := total L (mark w)

/-- The two lists on the right and left may be unrelated to the
ordinary list. Only their signed mark counts enter the test. -/
def Back (L R D : List (Box d)) (k a : Nat) :=
  ∀ w, hits D w + k*(hits L w/2) ≤ hits R w ∧
    (0<hits L w → hits D w + k*(hits L w/2) + 1 ≤ hits R w) ∧
    (Eligible a w → hits D w + k*(hits L w/2) + 1 ≤ hits R w + bit L w)

theorem stair_ok (h : ∀ b∈L, Stair b) : Clean L := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨⟨0,?_⟩,fun u => ih (stair_crop h u)⟩
    intro b hb i e _
    apply (h b hb).2
    rw [e]
    rfl

theorem hits_crop (B : List (Box (d+1))) (u : Cut) (w : Window d) :
    hits B (u,w)=hits (crop u B) w := mark_crop u B w

theorem hits_mod (L : List (Box d)) (w : Window d) :
    total L (vol w)%2=hits L w%2 := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    unfold hits at *
    rw [total_cons,total_cons,Nat.add_mod,ih,mark]
    omega

theorem hits_even (p : Even L) (w : Window d) : hits L w%2=0 := by
  rw [←hits_mod]
  exact p _

theorem back_letter (g : Back B U V k a) (v : Fin 3) :
    Back (crop (some v) B) (crop (some v) U) (crop (some v) V) k a := by
  intro w
  have r := g (some v,w)
  rw [hits_crop,hits_crop,hits_crop,bit_crop _ _ (by simp)] at r
  exact r

end Ternary.Bulbul
