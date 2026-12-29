import Ternary.CootbillCost

/-! Remove the three edges of a marked triangle, preserving even degrees. -/
namespace Ternary.Firetail
open Lower Chart
set_option maxHeartbeats 4110000
set_option maxRecDepth 4116

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd
open Active.Refine.Foot.Offset.Carrier
open Marshwren Paintedfinch Rosybill Chukar Treehunter Sittella Indigochick Fruitdove Longbill Fantailshrike Desertlark Gyrfalcon Trumpeter Plumetail Whimbrel Treetop Shortwing Hawkowl Forktail Duskywing Pinkfoot
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {p r s t u : Box d} {A : List (Box d)}

variable {z q : Window d} {j k : Fin d}
variable {E B : Window d → Prop} {g : Window d → Box d}
variable {F H K : Box d → Box d → Nat} {n : Nat}
structure Three (L : List (Box d)) (x : Window d) (F : Matrix d)
    (a b c : Box d) : Prop where
  ab : Edge L (lit x) a b
  bc : Edge L (lit x) b c
  ca : Edge L (lit x) c a
  rest : Closed L x F 4
  apart : ∀ s t, Edge L F s t → ¬ Is a b s t ∧ ¬ Is b c s t ∧ ¬ Is c a s t
  only : ∀ s t, Edge L (lit x) s t → Is a b s t ∨ Is b c s t ∨ Is c a s t ∨ Edge L F s t
  pay : Greenlet.due L x=Greenlet.fee L x a b+Greenlet.fee L x b c+
    Greenlet.fee L x c a+Paintedfinch.toll L x F

structure Four (L : List (Box d)) (x : Window d) (F : Matrix d)
    (r s t u : Box d) : Prop where
  rs : Edge L F r s
  st : Edge L F s t
  tu : Edge L F t u
  ur : Edge L F u r
  rt : r≠t
  su : s≠u
  only : ∀ v w, Edge L F v w → Is r s v w ∨ Is s t v w ∨ Is t u v w ∨ Is u r v w
  pay : Paintedfinch.toll L x F=Greenlet.fee L x r s+Greenlet.fee L x s t+
    Greenlet.fee L x t u+Greenlet.fee L x u r

theorem peel (h : CometCore.Twice L) (v : Seven L x) (t : Tri L x) :
    ∃ a b c F, Three L x F a b c := by
  obtain ⟨a,b,c,i,j,k,l,m,n⟩ := t
  have g : Closed L x (lit x) 7 := Paintedfinch.first h v.1 v.2
  have u : Edge L (lit x) a b := ⟨l,m,i⟩
  have w : Edge L (lit x) b c := ⟨m,n,j⟩
  have z : Edge L (lit x) c a := ⟨n,l,k⟩
  have ab := g.graph.ne u
  have bc := g.graph.ne w
  have ca := g.graph.ne z
  obtain ⟨H,j₁,p₁⟩ := g.start u
  obtain ⟨K,j₂,p₂⟩ := p₁.next (j₁.later w (by unfold Is;grind))
  have o := j₁.later z (by unfold Is;grind)
  obtain ⟨F,j₃,p₃⟩ := p₂.next (j₂.later o (by unfold Is;grind))
  refine ⟨a,b,c,F,u,w,z,p₃.finish,?_,?_,?_⟩
  · intro s t e
    exact ⟨j₁.fresh (j₂.earlier (j₃.earlier e)),j₂.fresh (j₃.earlier e),j₃.fresh e⟩
  · exact fun _ _ e => (j₁.split e).imp_right fun r => (j₂.split r).imp_right j₃.split
  rw [Paintedfinch.due h,j₁.pay,j₂.pay,j₃.pay]
  omega

end Ternary.Firetail
