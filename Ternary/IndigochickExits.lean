import Ternary.IndigochickStop

/-! Every compulsory star provides a distinct private exit. -/
namespace Ternary.Indigochick
open Lower Chart
set_option maxHeartbeats 4020000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
def Safe (L : List (Box d)) (a b : Box d) (x : Window d) : Prop :=
  ∀ p, Hint L x a b p → Remnant a b p x

def Ready (L : List (Box d)) (a b : Box d) (x : Window d) : Prop :=
  Two (Target L a b) (plan a b) x ∧
  ∀ p, Hint L x a b p → DoubleStop a b p

def Labels (L : List (Box d)) (a b : Box d) (g : Window d → Box d) : Prop :=
  ∀ y, Target L a b y → Apex L a b (g y) y

theorem escape (r : Labels L a b g) (f : ∀ z, ¬E z → Safe L a b z)
    (m : Target L a b y) (s : Stop a b (g y) k) :
    ∃ z, Turn (plan a b) y z k ∧ Private (plan a b) (Target L a b) E g y z := by
  obtain ⟨i,n⟩ := site s (r y m)
  obtain ⟨z,e,t⟩ := activate n y
  have v := Hawkowl.reverse e
  refine ⟨z,t,?_,⟨v,m⟩,?_⟩
  · apply Classical.byContradiction
    intro w
    have d := f z w _ ⟨y,.inr v,m.2,r y m⟩
    exact differs t ((star s d).trans i.symm)
  intro x u l
  have j := r x u.2
  rw [l] at j
  exact restore t u.1 ((site s j).1.trans i.symm)

theorem funded_exits (h : CometCore.Twice L) (r : Labels L a b g)
    (f : ∀ z, ¬E z → Safe L a b z) (v : ∀ z, B z → Ready L a b z) :
    Extra (plan a b) (Target L a b) E B g := by
  intro y m
  have l := r y m
  obtain ⟨k,s⟩ := stop_exists h l
  obtain ⟨z,_,p⟩ := escape r f m s
  refine ⟨⟨z,p⟩,?_⟩
  rintro ⟨x,n,i⟩
  obtain ⟨j,o,e,u,w⟩ := (v x n).2 _ ⟨y,.inr i,m.2,l⟩
  obtain ⟨d,a,b⟩ := escape r f m u
  obtain ⟨c,g,t⟩ := escape r f m w
  refine ⟨d,c,?_,b,t⟩
  intro q
  subst c
  exact differs a (g.2 j e)

end Ternary.Indigochick
