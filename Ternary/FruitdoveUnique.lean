import Ternary.FruitdoveActivate

/-! A missing edge can be restored at only one neighbour per instruction word. -/
namespace Ternary.Fruitdove
open Lower Chart
set_option maxHeartbeats 4010000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
theorem repair (w : Turn q x y k) (v : Mark a b y)
    (n : ¬Mark a b x) : ¬On (axis a k) (axis b k) (axis x k) := by
  intro t
  apply n
  apply marked.mpr
  intro l
  by_cases e : l=k
  · subst l;exact t
  rw [← w.2 _ e]
  exact marked.mp v l

theorem unique_hit (u : Step q x y) (v : Step q x z)
    (n : ¬Mark a b x) (h : Mark a b y) (g : Mark a b z) : y=z := by
  obtain ⟨k,s⟩ := identify u
  obtain ⟨j,t⟩ := identify v
  by_cases e : k=j
  · subst j
    exact turn_eq s t
  have a := marked.mp g k
  rw [t.2 _ e] at a
  exact False.elim (repair s h n a)

theorem restore (s : Turn q y z k) (u : Step q z x)
    (e : axis x k=axis y k) : x=y := by
  obtain ⟨j,t⟩ := identify u
  by_cases b : k=j
  · subst j
    obtain ⟨⟨i,l,m⟩,g⟩ := s
    have r : Turn q z y k := by
      refine ⟨⟨i,l,?_⟩,fun a b => (g a b).symm⟩
      rw [m,invol]
    exact turn_eq t r
  exact False.elim (differs s ((t.2 k b).symm.trans e))

end Ternary.Fruitdove
