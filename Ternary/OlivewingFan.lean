import Ternary.OlivewingRay

/-! A choice of orientation from three pair planes only. -/
namespace Ternary.Olivewing
open Lower Chart
set_option maxHeartbeats 5880000
set_option maxRecDepth 5886

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {x y a t : Ink}
open Moorhen

/-- Two gaps have been reached by changing only k. -/
structure Fan (L : List (Box d)) (v z : Window d) (i j k : Fin d) (a : Ink) : Prop where
  ij : i≠j
  left : Ray L v z i k
  right : Ray L v z j k
  face : Firm L [i,j] v
  empty : countAt L (child z i a)=0
  opened : ∀ w, countAt L (square v i j a w)=2

def Fans (L : List (Box d)) (z : Window d) (i j k : Fin d) :=
  ∃ v a, Fan L v z i j k a

theorem choose_fan (h : Double L) (ij : i≠j) (f : Firm L [i,j] v)
    (p : Ray L v z i k) (q : Ray L v z j k) :
    Fans L z i j k ∨ Fans L z j i k := by
  obtain ⟨a,ha⟩ := p.hole
  obtain ⟨t,ht⟩ := q.hole
  obtain ⟨b,u,w⟩ := bridge h p.firm p.ak p.step
  rcases orient h ij f p.ai q.ai u (p.missing ha w) (q.missing ht w) with g|g
  · exact .inl ⟨v,a,ij,p,q,f,ha,g⟩
  have f' : Firm L [j,i] v := f.sub (same _ _) (by intro r hr; simp at hr ⊢; grind)
  exact .inr ⟨v,t,ij.symm,q,p,f',ht,g⟩

theorem fans_agree (h : Double L) {w : Window d}
    (p : Fan L v z i j k a) (q : Fan L w z i j l t) : a=t := by
  obtain ⟨_,_,hz⟩ := bridge h p.left.firm p.left.ak p.left.step
  exact (p.left.missing p.empty hz).symm.trans (q.left.missing q.empty hz)

end Ternary.Olivewing
