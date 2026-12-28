import Ternary.BulbulAccount

/-! Mixed covers: all windows and arbitrary rearrangements preserving the marks. -/
namespace Ternary.Bulbul
open Lower Chart
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
variable {w : Window d}
variable {R D : List (Box d)} {U V : List (Box (d+1))} {a k : Nat}

theorem hits_join (L M : List (Box d)) (w : Window d) :
    hits (L++M) w=hits L w+hits M w := by
  simp [hits,total]

theorem mixed_back (h : Mixed L M) :
    Back L (L++M) [] 1 0 := by
  intro w
  have s := mixed_charge h w
  change 1 ≤ bit L w + hits M w at s
  have p := hits_even (even (mixed_even h)) w
  rw [hits_join,show hits ([] : List (Box d)) w=0 from rfl]
  omega

/-- Arbitrarily heavy windows can be used, including nonpoint ones. -/
theorem window (h : Mixed L M) (c : Clean L) (w : Window d) :
    2*2^d+hits L w ≤ 2*(L.length+M.length) := by
  have p := even (mixed_even h)
  have r := paid p c (mixed_back h) w
  have t := hits_even p w
  simp only [List.length_append,List.length_nil] at r
  omega

def blank : (j : Nat) → Window j
  | 0 => ()
  | j+1 => (none,blank j)

def Supports (A R : List (Box d)) := ∀ w, 0<hits A w → 0<hits R w

/-- A new list may rearrange the boxes; it need only keep their union of marks. -/
theorem compressed (h : Mixed L M) (c : Clean L) (s : Supports (L++M) R) :
    2^d ≤ R.length := by
  have g : Back L R [] 0 0 := by
    intro w
    have p := s w
    rw [hits_join] at p
    have t := mixed_back h w
    rw [hits_join] at t
    have r := t.2.2 (.inl rfl)
    rw [show hits ([] : List (Box d)) w=0 from rfl] at r ⊢
    omega
  have q := paid (even (mixed_even h)) c g (blank d)
  omega

end Ternary.Bulbul
