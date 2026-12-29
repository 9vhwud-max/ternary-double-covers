import Ternary.SittellaSurvive

/-! A gate records one actual star coordinate and its thin comparison. -/
namespace Ternary.Treehunter
open Lower Chart
set_option maxHeartbeats 4050000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem reverse_turn (w : Turn q x y k) : Turn q y x k := by
  obtain ⟨⟨i,m,e⟩,v⟩ := w
  refine ⟨⟨i,m,?_⟩,fun j n => (v j n).symm⟩
  rw [e,invol]

theorem follow (w : Turn q x y k) (t : Mark a b x)
    (u : On (axis a k) (axis b k) (axis y k)) : Mark a b y := by
  apply Fruitdove.marked.mpr
  intro j
  by_cases n : j=k
  · subst j;exact u
  rw [w.2 _ n]
  exact Fruitdove.marked.mp t j

theorem shrink {i : Fin 3} (w : Turn (plan a b) x y k) (v : axis x k=none)
    (u : axis y k=some i) (m : mode (axis a k) (axis b k)=some i) :
    Change a b x y := by
  refine ⟨fun z => axis z k,i,m,?_,?_,?_⟩
  · rintro p r ⟨z,l⟩
    exact touch (Fruitdove.marked.mp l k)
  · intro p r t
    exact ⟨v ▸ Fruitdove.marked.mp t k,fun z => follow w t (by rwa [u])⟩
  intro p r t
  exact ⟨u ▸ Fruitdove.marked.mp t k,fun z => follow (reverse_turn w) t (by rwa [v])⟩

def Gate (L : List (Box d)) (x : Window d) (a b p : Box d) (k : Fin d) : Prop :=
  ∃ (i : Fin 3) (y : Window d), axis x k=none ∧
    mode (axis a k) (axis b k)=some i ∧ axis b k=axis p k ∧ Thin L y ∧
    Apex L a b p y ∧ ∀ r s, Mark r s x → On (axis r k) (axis s k) (some i) → Mark r s y

def Pivot (L : List (Box d)) (x : Window d) (a b p : Box d) : Prop := ∃ k, Gate L x a b p k

end Ternary.Treehunter
