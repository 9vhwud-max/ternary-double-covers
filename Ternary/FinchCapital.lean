import Ternary.FinchPair

/-! A linear envelope retaining the residue modulo four of an isolated pair. -/
namespace Ternary.Finch
open Lower Chart
set_option maxHeartbeats 625000
set_option maxRecDepth 4096

open Joint hiding row
open Sora hiding credit

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis hiding degree
variable {f : Fin d → Fin d}

open Wagtail


open Magpie

def principal (p z : Nat) :=
  if p=2 then 4+z
  else if z=0 then min 60 (5*rate p - if p%4=2 then 2 else 0)
  else 5*rate p

def capital (arms p z : Nat) :=
  if arms=1 then principal p z
  else if arms=2 then 10*(p/3)
  else 0

theorem principal_blank (p q : Nat) :
    5*min 12 (parcel (p+2*q)) ≤ 5*rate p - (if p%4=2 then 2 else 0)+12*q := by
  unfold parcel rate
  by_cases a : p%4=2
  · rw [ite_eq_left a]
    by_cases b : q=0
    · subst q; omega
    omega
  rw [ite_eq_right a]; omega

theorem single_cost (p z q : Nat) (hz : z≤1) :
    5*single p z q ≤ principal p z+12*q := by
  unfold single principal
  by_cases a : p=2
  · rw [ite_eq_left a]
    by_cases b : q≤2
    · rw [ite_eq_left ⟨a,b⟩]
      omega
    rw [ite_eq_right (fun e => b e.2)]
    split
    · unfold parcel; omega
    · unfold rate; omega
  rw [ite_eq_right a,ite_eq_right (fun e => a e.1)]
  split
  · have := principal_blank p q; omega
  · omega

theorem reserve_cap (arms p z q : Nat) (h : arms=1 → z≤1) :
    5*charge3 arms p z q ≤ capital arms p z+12*q := by
  unfold charge3 capital
  by_cases a : arms=0
  · rw [ite_eq_left a]; omega
  by_cases b : arms=1
  · rw [ite_eq_right a,ite_eq_left b,ite_eq_left b]
    exact single_cost p z q (h b)
  rw [ite_eq_right a,ite_eq_right b,ite_eq_right b]
  split
  · by_cases t : q=0
    · subst q; omega
    omega
  · omega

end Ternary.Finch
