import Ternary.PaintedfinchToll

/-! A seven-edge tour accounting for all edges and their tolls. -/
namespace Ternary.Marshwren
open Lower Chart
set_option maxHeartbeats 4090000
set_option maxRecDepth 4096

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
def Seven (L : List (Box d)) (x : Window d) : Prop :=
  count L x=0 ∧ duos L (lit x)=7

def Tri (L : List (Box d)) (x : Window d) : Prop :=
  ∃ a b c, Mark a b x ∧ Mark b c x ∧ Mark c a x ∧ a∈L ∧ b∈L ∧ c∈L

structure Tour (L : List (Box d)) (x : Window d) (a b c r s t u : Box d) : Prop where
  ab : Edge L (lit x) a b
  bc : Edge L (lit x) b c
  cr : Edge L (lit x) c r
  rs : Edge L (lit x) r s
  st : Edge L (lit x) s t
  tu : Edge L (lit x) t u
  ua : Edge L (lit x) u a
  skips : a≠c ∧ b≠r ∧ c≠s ∧ r≠t ∧ s≠u ∧ t≠a ∧ u≠b
  only : ∀ v w, Edge L (lit x) v w → Is a b v w ∨ Is b c v w ∨
    Is c r v w ∨ Is r s v w ∨ Is s t v w ∨ Is t u v w ∨ Is u a v w
  pay : Greenlet.due L x=Greenlet.fee L x a b+Greenlet.fee L x b c+
    Greenlet.fee L x c r+Greenlet.fee L x r s+Greenlet.fee L x s t+
    Greenlet.fee L x t u+Greenlet.fee L x u a

theorem Tour.turn (k : Tour L x a b c r s t u) : Tour L x b c r s t u a := by
  obtain ⟨i,j,l,m,n,o,q⟩ := k.skips
  refine ⟨k.bc,k.cr,k.rs,k.st,k.tu,k.ua,k.ab,⟨j,l,m,n,o,q,i⟩,?_,?_⟩
  · intro v w e
    rcases k.only v w e with d|d
    · exact .inr (.inr (.inr (.inr (.inr (.inr d)))))
    exact Or.imp_right (Or.imp_right (Or.imp_right (Or.imp_right
      (Or.imp_right Or.inl)))) d
  have := k.pay
  omega

theorem triangle_free {v : Box d} (w : Trail L x F 3 a v) (t : ¬Tri L x) :
    a≠v := by
  intro u
  subst v
  exact t w.finish.triangle

end Ternary.Marshwren
