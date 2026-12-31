import Ternary.IbisLiftAssign

/-! One full slice rank plus the union rank of the other two. -/
namespace Ternary.IbisLift
open Cycle Lift
set_option maxHeartbeats 10820000
set_option maxRecDepth 10826

open TraceLine (Pt Even)
open TraceList (Null Total Free)
open TraceShell (grow)
variable {n : Nat} {x y : Pt n} {a b c : Fin 3} {t : Fin n}
variable {A B C D : List (Pt n)} {F G X Y Z : Pt n → Bool}
open IbisRegion (Set Within Reads Basis rank)
open IbisOrder (cup)
variable {P : Set (n+1)}
theorem lift (h : b≠a) (k : c≠a) (p : Basis (part P a) C)
    (q : Basis (cup (part P b) (part P c)) B) :
    B.length+C.length≤rank P := by
  have z := IbisHead.both (avoids h k P) q.2.1 p.2.1
  have u : Within P (B.map (IbisHead.vary (choose P b c))++C.map (grow a)) := by
    intro y m
    rcases List.mem_append.mp m with v|v
    · exact valid q.1 y v
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp v
    exact p.1 x l
  simpa only [List.length_append,List.length_map] using IbisPrice.lower u z

theorem price (P : Set (n+1)) (h : b≠a) (k : c≠a) :
    rank (part P a)+rank (cup (part P b) (part P c))≤rank P := by
  obtain ⟨C,p,e⟩ := IbisPrice.witness (part P a)
  obtain ⟨B,q,g⟩ := IbisPrice.witness (cup (part P b) (part P c))
  rw [←e,←g,Nat.add_comm]
  exact lift h k p q

end Ternary.IbisLift
