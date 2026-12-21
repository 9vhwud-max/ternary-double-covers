import Ternary.ExtraReserve
import Ternary.Cushion

namespace Ternary.Active.Refine.Foot.Offset.Free.Repay
open Lower Chart SupportCode Carrier Dual Cross
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d} {b c : Box d}
  {C : List (Pair d)}


/-- Retain the high-mass remainder, with a larger coefficient for t >= 3. -/
noncomputable def heavy (L : List (Box d)) (x : Window d) :=
  if 3 ≤ deg L x then 24 * (count L x - 2) - 8 * (deg L x - 3)
  else 12 * (count L x - 2)

def Tight (L : List (Box d)) (x : Window d) :=
  deg L x = 2 ∧ ∃ b c, atPoint L x = [b,c] ∧ pairs b = 2 ∧ pairs c = 2

noncomputable def back (L : List (Box d)) (x : Window d) :=
  inbound L x - 8 * (deg L x - 3 * (count L x - 1)) - if Tight L x then 4 else 0

noncomputable def fund (L : List (Box d)) := census 1 1 (fun x => heavy L x + back L x)

private theorem small (cov : Double L) (p : deg L x ≤ 2) (m : b ∈ atPoint L x) :
    fee b + give L b x ≤ 4*(3-deg L x) + (if deg L x = 2 ∧ pairs b = 2 then 2 else 0) := by
  have := physical cov m
  unfold fee rate give ticket
  rcases (show deg L x = 0 ∨ deg L x = 1 ∨ deg L x = 2 by omega) with e|e|e <;>
    rw [e] <;> (repeat' split) <;> omega

private theorem two_low (cov : Double L) (q : atPoint L x = [b,c]) (p : deg L x = 2) :
    fee b + give L b x + (fee c + give L c x) ≤
      8 + (if Tight L x then 4 else 0) := by
  have a : b ∈ atPoint L x := by simp [q]
  have g : c ∈ atPoint L x := by simp [q]
  have j := small cov (by omega : deg L x ≤ 2) a
  have k := small cov (by omega : deg L x ≤ 2) g
  simp only [p,true_and] at j k
  have l := physical cov a; have u := physical cov g
  have n : count L x = 2 := by rw [←point_size,q]; rfl
  have cheap {z : Box d} (h : 3 ≤ pairs z) (t : Thin L x) :
      fee z + give L z x = 2 := by
    simp [fee,rate,give,p,ticket,t,h,Nat.sub_eq_zero_of_le h,show pairs z ≠ 2 by omega]
  by_cases r : pairs b = 2
  · by_cases s : pairs c = 2
    · rw [ite_eq_left (show Tight L x from ⟨p,b,c,q,r,s⟩)]; simp only [r,s,ite_true] at j k; omega
    have := cheap (show 3 ≤ pairs c by omega) ⟨n,b,a,r⟩; simp only [r,ite_true] at j; omega
  by_cases s : pairs c = 2
  · have := cheap (show 3 ≤ pairs b by omega) ⟨n,c,g,s⟩; simp only [s,ite_true] at k; omega
  simp only [r,s,ite_false] at j k; omega


theorem point (cov : Double L) (x : Window d) :
    24 + 8 * deg L x + total (atPoint L x) fee + send L 0 x + (heavy L x + back L x) ≤
      24 * count L x + 24 * emptyAt L x + Cross.due L x + takeIn L 0 x := by
  have sin : takeIn L 0 x = inbound L x := by simp [takeIn,Cross.flow,inbound]
  rw [sin]
  by_cases z : count L x = 0
  · have e : atPoint L x = [] := List.length_eq_zero_iff.mp (by rw [point_size,z])
    have r (i) : bit L x i = 0 := by simp [bit,z]
    have v : deg L x = 0 := by rw [deg,funext r,sumI_zero]
    simp [back,heavy,inbound,e,v,emptyAt,z,total_nil,send,Cross.flow]
  have a : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  unfold heavy back
  by_cases h : 3 ≤ deg L x
  · have j : total (atPoint L x) fee ≤ total (atPoint L x) (fun _ => 0) := by
      apply total_le; intro b m
      have := physical cov m
      unfold fee rate; split <;> omega
    rw [total_const] at j
    have := available cov h
    rw [no_send h,ite_eq_left h]; omega
  rw [ite_eq_right h]
  have ss : send L 0 x = total (atPoint L x) (fun b => give L b x) := by simp [send,Cross.flow]
  rw [ss,Nat.add_assoc _ (total _ fee),←total_plus]
  by_cases p : count L x = 2 ∧ deg L x = 2
  · obtain ⟨b,c,q⟩ := Carrier.two p.1
    have u := two_low cov q p.2
    have k : (if Tight L x then 4 else 0) ≤ inbound L x := by
      split
      · next e =>
        obtain ⟨t,b,c,g,s,f⟩ := e
        have := Cross.receipt cov g (.inl ⟨t,s,f⟩)
        simp only [inbound,g,total_cons,total_nil]; omega
      omega
    rw [q,total_cons,total_cons,total_nil]; omega
  have f : total (atPoint L x) (fun b => fee b + give L b x) ≤
      total (atPoint L x) (fun _ => 4*(3-deg L x) + if deg L x = 2 then 2 else 0) := by
    apply total_le; intro b m
    have y := small cov (by omega : deg L x ≤ 2) m; split at y <;> split <;> omega
  rw [total_const,point_size] at f
  rcases (show deg L x = 0 ∨ deg L x = 1 ∨ deg L x = 2 by omega) with t|t|t <;>
    rw [t] at f <;> simp at f <;> omega

theorem reserve (cov : Double L) :
    24 * 4^d + 4 * (2^d * total L rate) + 2 * (2^d * doubles L) + fund L ≤
    24 * (2^d * L.length) + Cross.bill L := by
  have h := census_mono 1 1 (point cov)
  rw [census_add,census_add,census_add,census_add,census_const,census_mul,
    walk_fee,census_add,census_add,census_add,census_add,census_mul,census_count,census_mul,zero_sum] at h
  rw [show 1+3*1=4 by rfl] at h
  have a := Free.cover cov
  unfold holes at a
  unfold fund Cross.bill
  rw [census_add]; omega

end Ternary.Active.Refine.Foot.Offset.Free.Repay
