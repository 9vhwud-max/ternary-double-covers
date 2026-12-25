import Ternary.DrakeComplement

/-! The transfer uses all three children with equal horizontal weights. -/
namespace Ternary.Drake
open Lower Chart
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)}
def sent (L : List (Box d)) (i j : Fin d) (c : Window d) :=
  wider L c i * unpaid (units L c).length (live L c j)
def received (L : List (Box d)) (i j : Fin d) (c : Window d) :=
  wider L c i * refund (live L c j) (slots L c j) +
  unpaid (units L c).length (wider L c i) * (if j=i then 1 else 0)

theorem shifted (P Q : Nat) (h : Double L) (i j : Fin d) :
    census P Q (sent L i j) ≤ census P Q (received L i j) := by
  by_cases he : j = i
  · subst j
    apply census_mono; intro c
    have ht := live_bit L c i
    rcases (show live L c i = 0 ∨ live L c i = 1 by omega) with h'|h' <;>
      simp [sent,received,unpaid,h',refund] <;> grind
  apply grouped P Q i
  · intro c hc
    simp [sent,wider,live,hc]
  · intro c hc
    by_cases hz : units L c = []
    · by_cases ho : (edges L c i).length % 2 = 1
      · by_cases hw : (edges L c i).length = 3
        · simp [sent,wider,live_child L c i hc,child_good L c i hc,hz,hw,sum3]
        simp only [sent,received,wider,live_child L c i hc,child_good L c i hc,
          hz,List.length_nil,ite_true,ite_false,hw,he,ho,Nat.sub_zero,Nat.one_mul,
          Nat.mul_zero,Nat.add_zero]
        exact along h c i j (Ne.symm he) hc hz ho hw
      have em : (edges L c i).length % 2 = 0 := by omega
      simp [sent,wider,live_child L c i hc,hz,em,sum3]
    have hn : (units L c).length ≠ 0 := fun e => hz (List.length_eq_zero_iff.mp e)
    simp [sent,wider,live_child L c i hc,hn,sum3]

end Ternary.Drake
