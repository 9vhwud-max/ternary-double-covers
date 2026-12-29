import Ternary.MangotreeVisible

/-! A shared intersection charge cancels twice when both ends transmit. -/
namespace Ternary.Mangotree
open Lower Chart
set_option maxHeartbeats 4180000
set_option maxRecDepth 4186

open scoped Classical
open Active Active.Refine SupportCode Beacon CometInd Scaup
open Active.Refine.Foot.Offset.Carrier
open Weka Cisticola
variable {d : Nat} {x y : Window d} {a b c : Box d} {L : List (Box d)}
variable {i : Fin d} {v : Fin 3} {u : Cut}
open Skatebird Forktail Stoneturner Saltator
variable {s t : Side}

def pick (s : Side) (p : Nat) (v : Fin 3) := if s=.omitOne v then p else 0

def disparity (s t : Side) (p q : Nat) :=
  sum3 (fun v => if pick s p v=pick t q v then 0 else 1)

theorem charge_table (s t : Side) (p q : Nat) (m : p=0 ∨ p=1) (n : q=0 ∨ q=1) :
    disparity s t p q + 2*samePair s t*(p*q)=isPair s*p+isPair t*q := by
  rcases m with rfl|rfl <;> rcases n with rfl|rfl <;>
    cases s <;> cases t <;> rename_i i j <;> revert i j <;> decide +kernel

theorem amount (G : Switch d) (i : Fin d) (x : Window d) (b c : Box d) :
    toll G i x b c =
      disparity (axis b i) (axis c i) (gate G i x b) (gate G i x c)*visibly i b c x := by
  by_cases g : axis x i=none
  · simp [toll,visibly,g]
  have a (v : Fin 3) : Skatebird.cross (colour G i x v) x b c =
      (if pick (axis b i) (gate G i x b) v=pick (axis c i) (gate G i x c) v then 0 else 1)*
        lit x b c := by
    change (if colour G i x v b=colour G i x v c then 0 else lit x b c)=
      (if colour G i x v b=colour G i x v c then 0 else 1)*lit x b c
    split <;> simp
  simp only [toll,visibly,g,ite_false,disparity,sum3,a,Nat.add_mul]

noncomputable def endFee (G : Switch d) (i : Fin d) (b c : Box d) :=
  census 1 1 (fun x => gate G i x b*visibly i b c x)

noncomputable def bothFee (G : Switch d) (i : Fin d) (b c : Box d) :=
  census 1 1 (fun x => gate G i x b*gate G i x c*visibly i b c x)

theorem window_cost (G : Switch d) (i : Fin d) (b c : Box d) :
    census 1 1 (fun x => toll G i x b c) + 2*samePair (axis b i) (axis c i)*bothFee G i b c =
    isPair (axis b i)*endFee G i b c + isPair (axis c i)*endFee G i c b := by
  unfold endFee bothFee
  rw [←census_mul,←census_add,←census_mul,←census_mul,←census_add]
  apply congrArg (census 1 1)
  funext x
  have e : visibly i c b x=visibly i b c x := by rw [visibly,visibly,litSwap]
  rw [amount,e]
  have q := congrArg (fun z => z*visibly i b c x)
    (charge_table (axis b i) (axis c i) _ _ (binary G i x b) (binary G i x c))
  simpa only [Nat.add_mul,Nat.mul_assoc] using q

end Ternary.Mangotree
