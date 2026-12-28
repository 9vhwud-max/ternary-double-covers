import Ternary.FruitcrowSeparate

/-! An eight-pattern classification at the minimum, even without odd covering. -/
namespace Ternary.Fruitcrow
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}

open Wheatear
open Railbird
open Curassow
variable {P : List (Box 3)} {V : List (List (Box 3))}

theorem extra (h : Filled V) (n : V.length≤7) :
    27<total V (fun C => cap (shape C) t7) := by
  obtain ⟨a,b,c,k⟩ := overlap7 h n
  apply Nat.lt_of_not_ge;intro q
  have r : sumAt t7 (fun w => total V (fun C => firstBit C w))≤sizeAt t7 := by
    rw [sum_groups]
    exact Nat.le_trans (total_le _ _ _ (fun C m => bound (fitting (h.1 C m)) t7)) q
  have v : total V (fun C => surface C a b c)=1 :=
    on_path h.2 _ r (w:=(some a,some b,some c,())) (by simp [reads,t7])
  omega

theorem equality (h : Filled V) (n : V.length≤7) :
    freq V t0=3 ∧ freq V t1=0 ∧ freq V t2=0 ∧ freq V t3=0 ∧
    freq V t4=1 ∧ freq V t5=1 ∧ freq V t6=1 ∧ freq V t7=1 := by
  have q := seven h n
  unfold PatternSeven TightSeven at q
  obtain ⟨p,x,y,z,g⟩ := q
  have k := extra h n
  rw [sum_eight V (fun s => cap s t7)] at k
  change 27<1*freq V t0+2*freq V t1+2*freq V t2+2*freq V t3+
      6*freq V t4+6*freq V t5+6*freq V t6+18*freq V t7 at k
  refine ⟨p,x,y,z,?_⟩
  rcases g with t|t|t|t
  · exact t
  all_goals omega

end Ternary.Fruitcrow
