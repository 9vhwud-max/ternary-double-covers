import Ternary.SorrelRowsCharge

/-! Separation of three distinct occurrences. -/
namespace Ternary.SorrelTags
open Cycle Lift
set_option maxHeartbeats 13790000
set_option maxRecDepth 13796

variable {a b c d : Rat} {m n : Nat}
open SorrelOrder
open SorrelScalar (Bound)
variable {α β γ ι : Type}
open SorrelSum (tot)
variable {L : List ι} {I : List α}
open SorrelExchange (swap pairs)
open SorrelProduct (prodQ words across)
open SorrelSeries (Letter Code kernel)
variable {w : Code ι α} {x y z : ι} {e q : ι×ι}
open TraceLine (Apart)
open SorrelRows (good)
def Sep (I : List α) (w : Code ι α) (L : List ι) :=
  ∀ x∈L, ∀ y∈L, ∀ z∈L, x≠y → x≠z → y≠z →
    ∃ i∈I, Apart (w x i) (w y i) (w z i)

theorem sub {K : List ι} (h : Sep I w L) (s : ∀ i∈K, i∈L) :
    Sep I w K :=
  fun x a y b z c => h x (s x a) y (s y b) z (s z c)

theorem extend {J : List α} (h : Sep I w L) (s : ∀ i∈I, i∈J) :
    Sep J w L := by
  intro x a y b z c r t u
  obtain ⟨i,m,p⟩ := h x a y b z c r t u
  exact ⟨i,s _ m,p⟩

def Allows (I : List α) (u v : α → Letter) : Prop :=
  ∀ i∈I, u i≠v i

theorem limit (h : Sep I w L) {v : α → Letter}
    (s : x∈L) (t : y∈L) (u : z∈L) (k : x≠y)
    (a : Allows I v (w x)) (b : Allows I v (w y)) (c : Allows I v (w z)) :
    z=x ∨ z=y := by
  by_cases r : z=x
  · exact Or.inl r
  right
  apply Classical.byContradiction
  intro m
  obtain ⟨i,e,d⟩ := h x s y t z u k (Ne.symm r) (Ne.symm m)
  exact TraceCross.noThird (a i e) (b i e) (c i e) d

end Ternary.SorrelTags
