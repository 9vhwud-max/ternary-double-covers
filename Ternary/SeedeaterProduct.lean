import Ternary.YellowhammerFailure

/-! Pairwise clashes and exact cardinality for a Cartesian product of row systems. -/
namespace Ternary.Seedeater
open Lower Chart
set_option maxHeartbeats 3100000
set_option maxRecDepth 4096

open Greylag Rosella Piculet
variable {m n : Nat} {r s : Row (Fin m)} {u v : Row (Fin n)}
variable {R : List (Row (Fin m))} {S : List (Row (Fin n))}
def glue (r : Row (Fin m)) (u : Row (Fin n)) : Row (Fin (m+n)) :=
  Fin.addCases (motive:=fun _ => Mode) r u

def product (R : List (Row (Fin m))) (S : List (Row (Fin n))) :=
  R.flatMap fun r => S.map (glue r)

theorem left (r : Row (Fin m)) (u : Row (Fin n)) (i : Fin m) :
    glue r u (Fin.castAdd n i)=r i := Fin.addCases_left i

theorem right (r : Row (Fin m)) (u : Row (Fin n)) (i : Fin n) :
    glue r u (Fin.natAdd m i)=u i := Fin.addCases_right i

theorem left_clash (a : Clash r s) (u v : Row (Fin n)) :
    Clash (glue r u) (glue s v) := by
  obtain ⟨i,x⟩ := a
  exact ⟨Fin.castAdd n i,by rwa [left,left]⟩

theorem right_clash (a : Clash u v) (r s : Row (Fin m)) :
    Clash (glue r u) (glue s v) := by
  obtain ⟨i,x⟩ := a
  exact ⟨Fin.natAdd m i,by rwa [right,right]⟩

theorem clear (a : R.Pairwise Clash) (b : S.Pairwise Clash) :
    (product R S).Pairwise Clash := by
  rw [product,List.pairwise_flatMap]
  refine ⟨fun r _ => ?_,a.imp ?_⟩
  · rw [List.pairwise_map]
    exact b.imp fun h => right_clash h r r
  intro r s h x mx y my
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp mx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp my
  exact left_clash h u v

theorem size (R : List (Row (Fin m))) (S : List (Row (Fin n))) :
    (product R S).length=R.length*S.length := by
  induction R with
  | nil => simp [product]
  | cons r R ih =>
    change (S.map (glue r) ++ product R S).length=_
    rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

end Ternary.Seedeater
