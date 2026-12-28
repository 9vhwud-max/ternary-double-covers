import Ternary.BabblerMeet

/-! The three original low-only signals meet pairwise. -/
namespace Ternary.Babbler
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow Nunbird
variable {α : Type} {S : List α} {f : α → Signal d}
  {g : α → Signal (d+1)} {V : List (List (Box d))}
open Nighthawk Fruitcrow
variable {u : α → Signal 3} {B : List (Box 3)} {r : Pattern 3}

theorem trio (h : Good S u) (e : Covered S u B)
    (k : Railbird.base S u+B.length≤7) : TripleRows S u := by
  obtain ⟨⟨a,ma,sa,P,p,v,x,y⟩,⟨b,mb,sb,Q,q,w,z,l⟩,⟨c,mc,sc,R,r,t,o,n⟩⟩ :=
    three_rows h e k
  have ab := distinct (b:=b) p v x (y:=t5) (by rw [w];exact l) (by decide)
  have ac := distinct (b:=c) p v x (y:=t6) (by rw [t];exact n) (by decide)
  have bc := distinct (b:=c) q w z (y:=t6) (by rw [t];exact n) (by decide)
  refine ⟨a,ma,b,mb,c,mc,ab,ac,bc,sa,sb,sc,?_⟩
  rw [v,w,t]
  obtain ⟨P',ip,_,i,f⟩ := plane4 (V:=[P]) ⟨P,List.mem_cons_self,p,x,y⟩
  obtain ⟨Q',iq,_,j,g⟩ := plane5 (V:=[Q]) ⟨Q,List.mem_cons_self,q,z,l⟩
  obtain ⟨R',ir,_,k,h⟩ := plane6 (V:=[R]) ⟨R,List.mem_cons_self,r,o,n⟩
  rw [List.mem_singleton.mp ip] at f
  rw [List.mem_singleton.mp iq] at g
  rw [List.mem_singleton.mp ir] at h
  obtain ⟨c1,g1⟩ := transverse (f:=fun s => surface P i j s)
    (g:=fun s => surface Q i j s) (f.rows j) (g.rows i)
  obtain ⟨b1,g2⟩ := transverse (f:=fun s => surface P i s k)
    (g:=fun s => surface R i s k) (f.cols k) (h.rows i)
  obtain ⟨a1,g3⟩ := transverse (f:=fun s => surface Q s j k)
    (g:=fun s => surface R s j k) (g.cols k) (h.cols j)
  exact ⟨⟨(i,j,c1,()),g1⟩,⟨(i,b1,k,()),g2⟩,⟨(a1,j,k,()),g3⟩⟩

end Ternary.Babbler
