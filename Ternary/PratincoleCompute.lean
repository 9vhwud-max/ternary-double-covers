import Ternary.PratincoleQuote

/-! An executable price and the bridge to the propositional definition. -/
namespace Ternary.Pratincole
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}


def price : {d : Nat} → (Window d → Bool) → Nat
  | 0, f => if f () then 1 else 0
  | d+1, f => (Greylag.four (fun u => price (d:=d) (fun w => f (u,w)))+1)/2

theorem price_eq {f : Window j → Bool} {Z : Region j} (h : ∀ w, Z w ↔ f w=true) :
    bill Z = price f := by
  induction j with
  | zero => have := h ();rw [bill,price];split <;> split <;> grind
  | succ d ih =>
    have hl (u : Cut) : bill (j:=d) (fun w => Z (u,w)) =
        price (d:=d) (fun w => f (u,w)) := ih (fun w => h (u,w))
    rw [bill,price];simp only [hl]

def lit (B : List (Box (j+1))) (w : Window j) (v : Fin 3) :=
  B.any (fun b => decide (b.1=Side.omitOne v ∧ mark w b.2=1))

def tripleTest (B : List (Box (j+1))) (w : Window j) :=
  lit B w 0 && lit B w 1 && lit B w 2

theorem triple_iff (B : List (Box (j+1))) (w : Window j) :
    Triple B w ↔ tripleTest B w=true := by
  have ht : Triple B w ↔ ∀ v, lit B w v=true := by
    simp [Triple,lit,List.any_eq_true]
  rw [ht]
  simp only [tripleTest,Bool.and_eq_true]
  constructor
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩
  rintro ⟨⟨ha,hb⟩,hc⟩ v
  have he : ∀ z : Fin 3, z=0 ∨ z=1 ∨ z=2 := by decide
  rcases he v with rfl|rfl|rfl <;> assumption

theorem compute (B : List (Box (j+1))) :
    bill (Triple B) = price (tripleTest B) := price_eq (triple_iff B)

end Ternary.Pratincole
