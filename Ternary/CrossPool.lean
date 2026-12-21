import Ternary.CrossFund

namespace Ternary.Active.Refine.Foot.Offset.Free.Cross
open Lower Chart SupportCode Carrier Dual
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}
  {p : Pair d} {C : List (Pair d)}

def fee (b : Box d) := 4 * rate b + (if pairs b = 2 then 2 else 0)

def Mids (L : List (Box d)) (x : Window d) :=
  deg L x = 3 ∧ ∃ b c, atPoint L x = [b,c] ∧ pairs b + pairs c ≤ 7

noncomputable def extra (L : List (Box d)) (x : Window d) :=
  if Mids L x then 6 else 0

noncomputable def inbound (L : List (Box d)) (x : Window d) :=
  total (atPoint L x) (fun b => get L b x)

theorem available (cov : Double L) (h : 3 ≤ deg L x) :
    extra L x + 8 * (deg L x - 3 * (count L x - 1)) ≤ due L x + inbound L x := by
  unfold extra
  split
  · rename_i w
    obtain ⟨t,b,c,q,s⟩ := w
    have := receipt cov q (.inr ⟨by omega,by omega⟩)
    have e : count L x = 2 := by rw [←point_size,q]; rfl
    simp only [inbound,q,total_cons,total_nil]; omega
  have a : takeIn L 4 x ≤ inbound L x := by
    apply total_le; intro b _; split <;> omega
  unfold due; omega

private theorem small (cov : Double L) (p : deg L x ≤ 2) (m : b ∈ atPoint L x) :
    fee b + give L b x ≤ 4*(3-deg L x) + (if deg L x = 2 ∧ pairs b = 2 then 2 else 0) := by
  have := physical cov m
  unfold fee rate give ticket
  rcases (show deg L x = 0 ∨ deg L x = 1 ∨ deg L x = 2 by omega) with e|e|e <;>
    rw [e] <;> (repeat' split) <;> omega

private theorem two_low (cov : Double L) (q : atPoint L x = [b,c]) (p : deg L x = 2) :
    fee b + give L b x + (fee c + give L c x) ≤
      8 + (get L b x + get L c x) := by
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
    · have := receipt cov q (.inl ⟨p,r,s⟩); simp only [r,s,ite_true] at j k; omega
    have := cheap (show 3 ≤ pairs c by omega) ⟨n,b,a,r⟩; simp only [r,ite_true] at j; omega
  by_cases s : pairs c = 2
  · have := cheap (show 3 ≤ pairs b by omega) ⟨n,c,g,s⟩; simp only [s,ite_true] at k; omega
  simp only [r,s,ite_false] at j k; omega

theorem pool (cov : Double L) (x : Window d) :
    24 + 8 * deg L x + total (atPoint L x) fee + send L 0 x + extra L x ≤
      24 * count L x + 24 * emptyAt L x + due L x + takeIn L 0 x := by
  have sin : takeIn L 0 x = inbound L x := by simp [takeIn,flow,inbound]
  rw [sin]
  by_cases z : count L x = 0
  · have e : atPoint L x = [] := List.length_eq_zero_iff.mp (by rw [point_size,z])
    have r (i) : bit L x i = 0 := by simp [bit,z]
    have v : deg L x = 0 := by rw [deg,funext r,sumI_zero]
    simp [extra,Mids,e,v,emptyAt,z,total_nil,send,flow]; omega
  have a : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
  by_cases h : 3 ≤ deg L x
  · have j : total (atPoint L x) fee ≤ total (atPoint L x) (fun _ => 0) := by
      apply total_le; intro b m
      have := physical cov m
      unfold fee rate; split <;> omega
    rw [total_const] at j
    have := available cov h
    rw [no_send h]; omega
  rw [show extra L x = 0 from ite_eq_right (fun t => h (Nat.le_of_eq t.1.symm))]
  have ss : send L 0 x = total (atPoint L x) (fun b => give L b x) := by simp [send,flow]
  rw [ss,Nat.add_assoc _ (total _ fee),←total_plus]
  by_cases p : count L x = 2 ∧ deg L x = 2
  · obtain ⟨b,c,q⟩ := Carrier.two p.1
    have := two_low cov q p.2
    simp only [inbound,q,total_cons,total_nil]; omega
  have f : total (atPoint L x) (fun b => fee b + give L b x) ≤
      total (atPoint L x) (fun _ => 4*(3-deg L x) + if deg L x = 2 then 2 else 0) := by
    apply total_le; intro b m
    have y := small cov (by omega : deg L x ≤ 2) m; split at y <;> split <;> omega
  rw [total_const,point_size] at f
  rcases (show deg L x = 0 ∨ deg L x = 1 ∨ deg L x = 2 by omega) with t|t|t <;>
    rw [t] at f <;> simp at f <;> omega

end Ternary.Active.Refine.Foot.Offset.Free.Cross
