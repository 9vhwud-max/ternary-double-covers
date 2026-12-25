import Ternary.ShrikeTicket
import Ternary.DrakeQuota

/-! The three tariffs: a free triangle earns nothing, a wide line still pays in full. -/
namespace Ternary.Shrike
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
noncomputable def quota (L : List (Box d)) (c : Window d) :=
  if (units L c).length=2 then 128*paid L c+20*wide L c
  else if (units L c).length=4 then 91*count L c else 64*count L c

def fee (n g u a : Nat) :=
  if n=2 then 256*g+40*u else if n=4 then 91*a*n else 64*a*n
noncomputable def remit (L : List (Box d)) (i : Fin d) (c : Window d) :=
  fee (units L c).length (used L c i) (wider L c i) (live L c i)
noncomputable def due (L : List (Box d)) (i : Fin d) (c : Window d) :=
  if axis c i = none then sum3 (fun v => remit L i (child c i v)) else 0

private theorem pay3 (e n m k : Nat) (he : e%2=1)
    (hn : 2≤n ∧ n<e) (hm : 2≤m ∧ m<e) (hk : 2≤k ∧ k<e)
    (en : n%2=0) (em : m%2=0) (ek : k%2=0) (hs : n+m+k=2*e) :
    768 ≤ fee n (if e=3 then 1 else 0) (1-(if e=3 then 1 else 0)) 1 + fee m (if e=3 then 1 else 0) (1-(if e=3 then 1 else 0)) 1 +
      fee k (if e=3 then 1 else 0) (1-(if e=3 then 1 else 0)) 1 := by
  unfold fee
  by_cases h : e = 3 <;> simp only [h,ite_true,ite_false] <;>
    (repeat' split) <;> omega

theorem floor (h : Double L) (c : Window d) :
    768 ≤ 384*(units L c).length + sumI (fun i => due L i c) := by
  by_cases hz : units L c = []
  · obtain ⟨i, hi, ho, hp⟩ := assigned h c hz
    have ed := edge_pair L c i
    have hd := degree_bounds _ _ ed (even_degrees h c hz i hi) ho
    have he := even_degrees h c hz i hi
    have ht : 768 ≤ due L i c := by
      simp only [due,hi,ite_true,remit,used_child L c i hi hp,wider,child_good L c i hi,live_child L c i hi,
        child_edges L c hz i hi,hz,List.length_nil,ho,sum3]
      exact pay3 _ _ _ _ ho (hd 0) (hd 1) (hd 2) (he 0) (he 1) (he 2) (deg_sum _ _ ed)
    have := sumI_ge (fun i => due L i c) i
    omega
  · have he := even_units h c
    have := List.length_pos_iff.mpr hz
    omega


theorem reconcile (L : List (Box d)) (c : Window d) :
    sumI (fun i => remit L i c) = quota L c*(units L c).length := by
  by_cases he : (units L c).length = 2
  · simp only [remit,fee,he,ite_true,sumI_mul,sumI_add,quota,paid,wide]
    grind
  by_cases hf : (units L c).length = 4 <;>
    simp [remit,fee,he,hf,sumI_end,sumI_mul,quota,count] <;> grind

end Ternary.Shrike
