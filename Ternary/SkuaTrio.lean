import Ternary.SkuaTally

/-! A charge across the three children of one live line. -/
namespace Ternary.Skua
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}

open Plover
open Heron Pine

/-- Deficit of a light window relative to half of the available directions. -/
def gap (n y u : Nat) := if n=2 then 2*u-2*y else 0

def weak (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  gap (countAt L v) (useAt L J v) J.length

def spent (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  2*useAt L J v*storm L v

def fund (L : List (Box d)) (J : List (Fin d)) (v : Window d) :=
  (3*J.length+2)*storm L v + weak L J v

theorem trio (u a b c m n r l : Nat) (hp : a+b+c ≤ 4*u+2)
    (hm : 2≤m ∧ m<l) (hn : 2≤n ∧ n<l) (hr : 2≤r ∧ r<l)
    (em : m%2=0) (en : n%2=0) (er : r%2=0) (he : m+n+r=2*l) :
    2*a*(if 4≤m then 1 else 0) + 2*b*(if 4≤n then 1 else 0) + 2*c*(if 4≤r then 1 else 0) ≤
    ((3*u+2)*(if 4≤m then 1 else 0) + gap m a u) +
    ((3*u+2)*(if 4≤n then 1 else 0) + gap n b u) +
    ((3*u+2)*(if 4≤r then 1 else 0) + gap r c u) := by
  rcases (show (m=2 ∧ n=2 ∧ r=2) ∨ (m=2 ∧ 4≤n ∧ 4≤r) ∨
      (4≤m ∧ n=2 ∧ 4≤r) ∨ (4≤m ∧ 4≤n ∧ r=2) ∨ (4≤m ∧ 4≤n ∧ 4≤r) by omega) with
    ⟨rfl,rfl,rfl⟩|⟨rfl,hb,hc⟩|⟨ha,rfl,hc⟩|⟨ha,hb,rfl⟩|⟨ha,hb,hc⟩
  · simp
  · simp [gap,hb,hc,show n≠2 by omega,show r≠2 by omega]; omega
  · simp [gap,ha,hc,show m≠2 by omega,show r≠2 by omega]; omega
  · simp [gap,ha,hb,show m≠2 by omega,show n≠2 by omega]; omega
  · simp [gap,ha,hb,hc,show m≠2 by omega,show n≠2 by omega,show r≠2 by omega]; omega

theorem transverse_sum (h : Double L) (hj : J.Nodup) {i : Fin d} (hi : i∈J)
    (hs : axis c i = none) (hz : units L c=[]) :
    sum3 (fun z => useAt L J (child c i z)) ≤ 4*J.length+2 := by
  let a (z : Fin 3) (j : Fin d) := live L (child c i z) j
  have ht (j : Fin d) (hj' : j ∈ J.erase i) : a 0 j+a 1 j+a 2 j ≤ 2 := by
    have hn : i≠j := by intro e; subst j; exact hj.not_mem_erase hj'
    have := transverse h c i j hn hs hz
    have h0 := live_bit L (child c i 0) j
    have h1 := live_bit L (child c i 1) j
    have h2 := live_bit L (child c i 2) j
    unfold a; omega
  have he := total_le _ _ _ ht
  rw [total_plus,total_plus,total_const,List.length_erase_of_mem hi] at he
  have hd (z : Fin 3) : useAt L J (child c i z) ≤ 2 + 2*total (J.erase i) (a z) := by
    change 2*total J (a z) ≤ _
    rw [FiberPair.total_perm (List.perm_cons_erase hi),total_cons]
    have hh : a z i ≤ 1 := live_bit L _ _
    omega
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  have := List.length_pos_of_mem hi
  simp only [sum3]
  omega

theorem live_charge (h : Double L) (hj : J.Nodup) {i : Fin d} (hi : i∈J)
    (hs : axis c i = none) (hz : units L c=[]) (ho : (edges L c i).length % 2 = 1) :
    sum3 (fun z => spent L J (child c i z)) ≤ sum3 (fun z => fund L J (child c i z)) := by
  have hp := transverse_sum h hj hi hs hz
  have ep := edge_pair L c i
  have ev := even_degrees h c hz i hs
  have eb := degree_bounds _ _ ep ev ho
  simp only [sum3,spent,fund,storm,weak,countAt,child_edges L c hz i hs]
  exact trio _ _ _ _ _ _ _ _ hp (eb 0) (eb 1) (eb 2) (ev 0) (ev 1) (ev 2) (deg_sum _ _ ep)

end Ternary.Skua
