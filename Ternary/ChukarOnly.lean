import Ternary.ChukarTwo

/-! Two possible missing-chord tips give at most two actual neighbours. -/
namespace Ternary.Chukar
open Lower Chart
set_option maxHeartbeats 4060000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
theorem unique (n : ¬Facet a b p x)
    (u : Notice (Target L a b) (plan a b) x y)
    (v : Notice (Target L a b) (plan a b) x z)
    (s : Apex L a b p y) (t : Apex L a b p z) : y=z := by
  obtain ⟨i,j,k⟩ := s.2.2.2.2.2.2.1
  obtain ⟨_,l,m⟩ := t.2.2.2.2.2.2.1
  by_cases f : Mark a p x
  · have g : ¬Mark b p x := fun w => n ⟨near_mark (.inr u.1) i,f,w⟩
    exact unique_hit u.1 v.1 g k m
  exact unique_hit u.1 v.1 f j l

theorem two_only (h : CometCore.Twice L) (u : a∈L) (v : b∈L)
    (w : ∀ p, Hint L x a b p → ¬Facet a b p x)
    (k : ∀ p, Hint L x a b p → p=s ∨ p=t) :
    Two (Target L a b) (plan a b) x := by
  intro y z i j e q m
  obtain ⟨a1,f1⟩ := link h i.2.2 u v i.2.1
  obtain ⟨a2,f2⟩ := link h j.2.2 u v j.2.1
  obtain ⟨a3,f3⟩ := link h m.2.2 u v m.2.1
  have b1 : Hint L x a b a1 := ⟨y,.inr i.1,i.2.2,f1⟩
  have b2 : Hint L x a b a2 := ⟨z,.inr j.1,j.2.2,f2⟩
  have b3 : Hint L x a b a3 := ⟨q,.inr m.1,m.2.2,f3⟩
  have n : a1≠a2 := fun c => e (unique (w _ b2) i j (c ▸ f1) f2)
  have f : a3=a1 ∨ a3=a2 := by
    have := k _ b1
    have := k _ b2
    have := k _ b3
    grind
  rcases f with rfl|rfl
  · exact .inl (unique (w _ b3) m i f3 f1)
  exact .inr (unique (w _ b3) m j f3 f2)

end Ternary.Chukar
