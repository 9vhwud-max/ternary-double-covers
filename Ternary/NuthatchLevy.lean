import Ternary.NuthatchTiny

/-! Discount each edge that meets a target. A double edge also benefits on ordinary axes. -/
namespace Ternary.Nuthatch
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint hiding row
open Sora

variable {d : Nat} {L : List (Box d)} {s i j k l : Fin d} {o : Fin d → Z}
variable {v u w : Z} {b : Box d}

open Ibis
variable {f : Fin d → Fin d}

open Wagtail

def hint (L : List (Box d)) (s i j k : Fin d) :=
  if k ≠ s ∧ Xij L i k ≠ 1 ∧ Xij L j k ≠ 1 then 1 else 0

def toll (p b u : Nat) :=
  if p=2 then (if u=0 then b else 2) else if 4 ≤ p then 2*u else 0

def fee (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j k : Fin d) :=
  toll (Xij L i j) (hint L s i j k) (pick s f i k + pick s f j k)

def budget (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j k : Fin d) :=
  if k=i ∨ k=j then 0 else rate (Xij L i j) - fee L s f i j k

theorem budget_rev (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (i j k : Fin d) :
    budget L s f i j k = budget L s f j i k := by
  have g : hint L s i j k = hint L s j i k := by unfold hint; grind
  unfold budget fee; rw [Xij_symm L i j,g,Nat.add_comm (pick s f i k)]; grind

theorem toll_bound {p b u : Nat} (x : b ≤ 1) (y : u ≤ 2) :
    toll p b u ≤ rate p := by
  unfold toll rate; split <;> split <;> omega

theorem hint_bit (L : List (Box d)) (s i j k : Fin d) : hint L s i j k ≤ 1 := by
  unfold hint; split <;> decide

theorem balance (L : List (Box d)) (s : Fin d) (f : Fin d → Fin d) (D : Distinct i j k) :
    budget L s f i j k + fee L s f i j k = rate (Xij L i j) := by
  have t := pick_one s f i k; have := pick_one s f j k
  rw [budget,ite_eq_right (show ¬(k=i ∨ k=j) from fun e => e.elim D.2.1.symm D.2.2.symm)]
  exact Nat.sub_add_cancel (toll_bound (hint_bit L s i j k) (by omega))

theorem pick_load (F : Routing L s f) {i k : Fin d} (z : 0 < pick s f i k) :
    3 ≤ Xij L i k := (F.aim (Nat.le_antisymm (pick_one s f i k) z)).heavy

theorem pick_off (F : Routing L s f) {i k : Fin d} (z : Xij L i k < 3) :
    pick s f i k = 0 := by
  by_cases a : 0 < pick s f i k
  · have := pick_load F a; omega
  omega

theorem pick_two (s : Fin d) (f : Fin d → Fin d) (i : Fin d) (jk : j ≠ k) :
    pick s f i j + pick s f i k ≤ 1 := by unfold pick; grind

theorem discount_fit {p r b c u v : Nat} (a : 0 < p) (e : 0 < r)
    (h : b ≤ 1) (g : c ≤ 1) (bh : r=1 → b=0) (cg : p=1 → c=0)
    (hu : 0<u → 3 ≤ r) (hv : 0<v → 3 ≤ p) (z : u+v ≤ 1) :
    toll p b u + toll r c v ≤ cut p r := by
  unfold toll cut
  by_cases x : p=1
  · have := cg x; grind
  by_cases y : r=1
  · have := bh y; grind
  by_cases m : p=2
  · by_cases n : r=2 <;> grind
  by_cases n : r=2
  · grind
  grind

theorem fee_fit (F : Routing L s f) (D : Distinct i j k)
    (q : Xij L i k=0) (a : 0<Xij L i j) (b : 0<Xij L j k) :
    fee L s f i j k + fee L s f j k i ≤ cut (Xij L i j) (Xij L j k) := by
  have t := pick_off F (i:=i) (k:=k) (by omega)
  have r := pick_off F (i:=k) (k:=i) (by rw [Xij_symm]; omega)
  rw [fee,fee,t,r,Nat.zero_add,Nat.add_zero]
  apply discount_fit a b (hint_bit L s i j k) (hint_bit L s j k i)
  · intro e; simp [hint,e]
  · intro e; simp [hint,Xij_symm L j i,e]
  · exact pick_load F
  · intro u; rw [Xij_symm L i j]; exact pick_load F u
  exact pick_two s f j D.2.1.symm

end Ternary.Nuthatch
