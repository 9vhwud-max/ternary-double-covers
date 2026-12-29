import Ternary.RiverternChange

/-! The last two pairs are forced to choose opposite changes of basis. -/
namespace Ternary.Rivertern
open Lower Chart
set_option maxHeartbeats 4850000
set_option maxRecDepth 4856

open scoped Classical
open Chart.Step CometInd Coucal Ploverling
variable {d k : Nat} {a b c : Box d} {A B C L M : List (Box d)}
variable {s t u : Side} {v : Fin 3} {G : List (Box (d+1))}
open Duskywing
open Nightowl
variable {x y : Option (Fin 3)}
open Gouldian Active
open Parrotfinch
open Jackalhawk
open Crestedhawk
open Yellowcrown
variable {i : Fin (d+1)} {l m n r : Box (d+1)}

open Tuftbill
variable {w : Side} {f : Box d}
open Leaflove
open Halfcollar

variable {l' m' : Box (d+1)}

theorem conflict (e : Form i l m s a t b) (h : Form i n r s a u c)
    (w : Separate [l,m] [n,r]) : False := by
  obtain ⟨x,g,v⟩ := e.witness
  obtain ⟨y,k,q⟩ := h.witness
  exact w x g y k (v.agree q (fun _ => rfl))

theorem combine (e : Changed i n r s a t b) (h : Changed i l' m' s a t b)
    (q : Separate [n,r] [l',m']) :
    ∃ (z : Side) (g : Box d), SumSide s t z ∧ SumBox a b g ∧
      ((Form i n r s g z b ∧ Form i l' m' t g z a) ∨
       (Form i n r t g z a ∧ Form i l' m' s g z b)) := by
  obtain ⟨z,g,u,v,w⟩ := e
  obtain ⟨z',g',u',v',w'⟩ := h
  have ez := unique_sum u u'
  subst z'
  have eq (p) : hit g' p=hit g p := (v' p).symm.trans (v p)
  refine ⟨z,g,u,v,?_⟩
  rcases w with k|k <;> rcases w' with j|j
  · exact False.elim (conflict k (j.relabel eq) q)
  · exact .inl ⟨k,j.relabel eq⟩
  · exact .inr ⟨k,j.relabel eq⟩
  · exact False.elim (conflict k (j.relabel eq) q)

theorem forced (h : CometCore.Twice (triad [l,m] [n,r] [l',m']))
    (v : Solid (triad [l,m] [n,r] [l',m'])) (j : live l m) :
    ∃ (i : Fin (d+1)) (s t z : Side) (a b g : Box d),
      Form i l m s a t b ∧ SumSide s t z ∧ SumBox a b g ∧
      ((Form i n r s g z b ∧ Form i l' m' t g z a) ∨
       (Form i n r t g z a ∧ Form i l' m' s g z b)) := by
  obtain ⟨i,u,x⟩ := pivot (first_solid v) j
  have w : Form i l m (axis l i) (shrink l i) (axis m i) (shrink m i) :=
    .inl ⟨at_slot l i,at_slot m i⟩
  obtain ⟨p,q,o⟩ := separation v
  obtain ⟨z,g,y,f,k⟩ := combine
    (replace_pair (fun a => (common_parity h a).1) p w u x)
    (replace_pair (fun a => (common_parity h a).2) q w u x) o
  exact ⟨i,_,_,z,_,_,g,w,y,f,k⟩

end Ternary.Rivertern
