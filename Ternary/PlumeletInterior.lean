import Ternary.PlumeletGrow

/-! At least twice the dimension away from the corners and their neighbours. -/
namespace Ternary.Plumelet
open Cycle Lift
set_option maxHeartbeats 6740000
set_option maxRecDepth 6746

open Stonebird Goldwing

theorem base_five :
    ∀ i j k : Fin 4, i.val+j.val+k.val=5 → 2*5 ≤ ways 5 i.val j.val k.val := by
  decide +kernel

theorem interior {d i j k : Nat} (t : 5≤d) (p : i+j+k=d)
    (a : i+2≤d) (b : j+2≤d) (c : k+2≤d) : 2*d ≤ ways d i j k := by
  induction d generalizing i j k with
  | zero => omega
  | succ d ih =>
    by_cases r : 5≤d
    · obtain ⟨u,v,w,y,z,m,n,l⟩ := sorted p a b c
      rw [l,ways,ite_eq_left (by omega : 0<u),ite_eq_left (by omega : 0<v)]
      have g := nonconstant (d:=d) (i:=u) (j:=v-1) (k:=w)
        (by omega) (by omega) (by omega) (by omega)
      have z' := ih (i:=u-1) (j:=v) (k:=w) r
        (by omega) (by omega) (by omega) (by omega)
      omega
    have m : d=4 := by omega
    subst d
    exact base_five ⟨i,by omega⟩ ⟨j,by omega⟩ ⟨k,by omega⟩ p

end Ternary.Plumelet
