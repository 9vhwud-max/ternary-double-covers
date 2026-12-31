import Ternary.AcornjayCriterion

/-! Three distinct global words must agree at some coordinate. -/
namespace Ternary.Acornjay
open Cycle Lift
set_option maxHeartbeats 7600000
set_option maxRecDepth 7606

open Rustywing (Hue)
open Amberwing (tag)
open Waterjay (coord MatrixAt)
open Rainjay (alt away alternatives)
open Limetail (distinct banned)
open Swiftjay (spot cell)
open Snowjay (word)
variable {d k : Nat}
open Clayjay (Thin Block Avoid)
open Stonjay (projection)
open Birchjay (Sparse Distinguished)
open Marshjay (Colors)
open Rushjay (Cap)
open Wrenjay (Sees Separates)
open Shalejay (all_squares)

def Triple (L : List (Box d)) (i : Fin d) (x : Hue) (c e f : Box d) :=
  c∈L ∧ e∈L ∧ f∈L ∧ word c i=x ∧ word e i=x ∧ word f i=x ∧
    word c≠word e ∧ word c≠word f ∧ word e≠word f

theorem extract {L : List (Box d)} {i : Fin d} {x : Hue} (h : Busy L i x) :
    ∃ c e f, Triple L i x c e f := by
  obtain ⟨c,m,p,_,_⟩ := h (fun _ => 0) (fun _ => 0)
  obtain ⟨e,n,q,r,_⟩ := h (word c) (word c)
  obtain ⟨f,k,s,t,u⟩ := h (word c) (word e)
  exact ⟨c,e,f,m,n,k,p,q,s,r.symm,t.symm,u.symm⟩

theorem three {L : List (Box d)} (h : Double L) (n : L.length≤2^d) :
    ∃ i x c e f, Triple L i x c e f := by
  obtain ⟨i,x,t⟩ := crowded h n
  exact ⟨i,x,extract t⟩

end Ternary.Acornjay
