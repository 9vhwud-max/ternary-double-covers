import Ternary.BellbirdWidth

/-! A 24-row table retaining singleton losses. -/
namespace Ternary.Bellbird
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Joint hiding row
open Zinc Birch Wren Xylem Cedar Quill Yarrow Thorn Support Larch Violet Willow Kestrel Chough Chickadee Grouse Blackbird Guillemot Killdeer Goldfinch Mockingbird Tinamou Towhee Chiffchaff Starling Puffin Cockatoo Cacique Seriema Puffbird
variable {L : List (Box 6)} {s t j a b c i : I} {u v w l r z α β : Letter}



variable {k o δ ε y : Letter}

def base (k : Nat) := if k=0 then 18 else if k=1 then 14 else if k=2 then 6 else 0
def due (r : Nat) := if r=1 then 18 else if r=2 then 20 else if r=3 then 8 else 0
def fullFee (r : Nat) := if r=5 then 16 else 0
def bridge (s : I) (α : Letter) (x : Box 6) :=
  if rest s α x=2 ∧ outsideRank s x=2 then 1 else 0
def stray (s : I) (α : Letter) (x : Box 6) :=
  if ht x s α=1 ∧ bit x s=0 ∧ outsideRank s x=2 then 1 else 0

def lhs (p a r k : Nat) :=
  2*base k+(1+p-a)*due r+16*a+2*(a*pointLine r)+16*r+
    16*(if k=6 then 1 else 0)+7*(if k=0 then 1 else 0)+
    2*(if k=1 ∧ p=0 then 1 else 0)+8*(if k=3 ∧ p=0 then 1 else 0)+
    8*(if a=1 ∧ p=0 ∧ r=2 then 1 else 0)
def rhs (p a r : Nat) :=
  64+(1+p-a)*fullFee r+a*2^r+8*(if 1+p-a=2 ∧ r=2 then 1 else 0)

/-- Two binary flags and six projected ranks; no common labelling. -/
theorem small_table (x : Box 6) (s : I) (α : Letter) :
    lhs (bit x s) (ht x s α) (outsideRank s x) (pairs x) ≤
      rhs (bit x s) (ht x s α) (outsideRank s x) := by
  have a : ∀ (p y : Fin 2) (r : Fin 6),
      lhs p y r (r.val+p.val) ≤ rhs p y r := by decide +kernel
  have z : pairs x=pairs (shrink x s)+bit x s := pairs_shrink x s
  have := pairs_le (shrink x s)
  have := Kestrel.bits x s
  have := hit_cases x s α
  have k : outsideRank s x+bit x s=pairs x := by unfold outsideRank; omega
  have e := a ⟨bit x s,by omega⟩ ⟨ht x s α,by omega⟩
    ⟨outsideRank s x,by unfold outsideRank; omega⟩
  change lhs _ _ _ (outsideRank s x+bit x s) ≤ _ at e
  rwa [k] at e

end Ternary.Bellbird
