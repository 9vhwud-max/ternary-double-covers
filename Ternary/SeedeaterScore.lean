import Ternary.SeedeaterProduct

/-! Exact replication factors for every one-axis score on a product. -/
namespace Ternary.Seedeater
open Lower Chart
set_option maxHeartbeats 3100000
set_option maxRecDepth 4096

open Greylag Rosella Piculet
variable {m n : Nat} {r s : Row (Fin m)} {u v : Row (Fin n)}
variable {R : List (Row (Fin m))} {S : List (Row (Fin n))}
theorem append (R S : List (Row (Fin n))) (X : Crane.Cuts n) :
    Piculet.score (R++S) X=Piculet.score R X+Piculet.score S X := by
  induction R with
  | nil => simp [Piculet.score]
  | cons r R ih =>
    rw [List.cons_append,Piculet.score,Piculet.score,ih,Int.add_assoc]

theorem map_left (r : Row (Fin m)) (S : List (Row (Fin n))) (i : Fin m) (x : Cut) :
    Piculet.score (S.map (glue r)) [(Fin.castAdd n i,x)] =
      term r [(i,x)] * ↑S.length := by
  induction S with
  | nil => simp [Piculet.score]
  | cons u S ih =>
    rw [List.map_cons,Piculet.score,ih,List.length_cons,Int.natCast_add,Int.mul_add]
    simp only [term,left,Int.natCast_one,Int.mul_one]
    omega

theorem map_right (r : Row (Fin m)) (S : List (Row (Fin n))) (i : Fin n) (x : Cut) :
    Piculet.score (S.map (glue r)) [(Fin.natAdd m i,x)] = Piculet.score S [(i,x)] := by
  induction S with
  | nil => rfl
  | cons u S ih =>
    rw [List.map_cons,Piculet.score,ih,Piculet.score]
    simp only [term,right]

theorem price_left (R : List (Row (Fin m))) (S : List (Row (Fin n))) (i : Fin m)
    (x : Cut) : Piculet.score (product R S) [(Fin.castAdd n i,x)] =
      Piculet.score R [(i,x)] * ↑S.length := by
  induction R with
  | nil => simp [product,Piculet.score]
  | cons r R ih =>
    change Piculet.score (S.map (glue r) ++ product R S) _=_
    rw [append,map_left,ih,Piculet.score,Int.add_mul]

theorem price_right (R : List (Row (Fin m))) (S : List (Row (Fin n))) (i : Fin n)
    (x : Cut) : Piculet.score (product R S) [(Fin.natAdd m i,x)] =
      ↑R.length * Piculet.score S [(i,x)] := by
  induction R with
  | nil => simp [product,Piculet.score]
  | cons r R ih =>
    change Piculet.score (S.map (glue r) ++ product R S) _=_
    rw [append,map_right,ih,List.length_cons,Int.natCast_add,Int.natCast_one,
      Int.add_mul,Int.one_mul,Int.add_comm]

end Ternary.Seedeater
