import Ternary.PineLines

/-! A wide line through a light child forces unpaid transverse slots on its heavy children. -/
namespace Ternary.Chart.Pine
open Lower Cube
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : Nat} {L : List (Box d)}

def debit (n a : Nat) := if n = 2 then 2*a else 0
def credit (n a p : Nat) := if n = 2 then 0 else if a = 1 then 0 else p

private theorem one_light (p q r a b c m n : Nat)
    (hm : 4 ≤ m) (hn : 4 ≤ n)
    (ha : a ≤ 1) (ha' : a = 1 → p = 2)
    (hb : b = 1 → q = m) (hc : c = 1 → r = n)
    (hp : p ≤ q+r) (hq : q ≤ p+r) (hr : r ≤ p+q)
    (h : ¬ (a=1 ∧ b=1 ∧ c=1)) :
    debit 2 a ≤ credit m b q + credit n c r := by
  unfold debit credit
  simp only [ite_true,show m ≠ 2 by omega,show n ≠ 2 by omega,ite_false]
  split <;> split <;> omega

private theorem line (l n m r a b c p q s t : Nat)
    (hl : l % 2 = 1) (hw : l ≠ 3)
    (hx : 2 ≤ n ∧ n < l) (hy : 2 ≤ m ∧ m < l) (hz : 2 ≤ r ∧ r < l)
    (ex : n % 2 = 0) (ey : m % 2 = 0) (ez : r % 2 = 0)
    (he : n+m+r = 2*l)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (fa : a = 1 → p = n) (fb : b = 1 → q = m) (fc : c = 1 → s = r)
    (ht : p+q+s = 2*t) (hp : p ≤ t) (hq : q ≤ t) (hs : s ≤ t)
    (h : ¬ (a=1 ∧ b=1 ∧ c=1)) :
    debit n a + debit m b + debit r c ≤
    credit n a p + credit m b q + credit r c s := by
  by_cases nx : n = 2
  · subst n
    have ho := one_light p q s a b c m r (by omega) (by omega) ha fa fb fc
      (by omega) (by omega) (by omega) h
    rw [show debit m b = 0 by unfold debit; split <;> omega,
      show debit r c = 0 by unfold debit; split <;> omega]
    omega
  by_cases ny : m = 2
  · subst m
    have ho := one_light q p s b a c n r (by omega) (by omega) hb fb fa fc
      (by omega) (by omega) (by omega) (by omega)
    rw [show debit n a = 0 by simp [debit,nx],
      show debit r c = 0 by unfold debit; split <;> omega]
    omega
  by_cases nz : r = 2
  · subst r
    have ho := one_light s p q c a b n m (by omega) (by omega) hc fc fa fb
      (by omega) (by omega) (by omega) (by omega)
    rw [show debit n a = 0 by simp [debit,nx],show debit m b = 0 by simp [debit,ny]]
    omega
  simp [debit,nx,ny,nz]

def slots (L : List (Box d)) (c : Window d) (j : Fin d) :=
  total (units L c) (fun b => isPair (axis b j))

theorem slot_all (L : List (Box d)) (c : Window d) (j : Fin d)
    (hj : live L c j = 1) : slots L c j = (units L c).length := by
  have he : total (units L c) (fun _ => 1) = (units L c).length := by rw [total_const,Nat.one_mul]
  unfold slots
  rw [← he]
  apply Nat.le_antisymm <;> apply total_le <;> intro b hb <;> rw [live_pair hj b hb] <;> omega

private theorem along (h : Double L) (c : Window d) (i j : Fin d)
    (hne : i ≠ j) (hi : axis c i = none) (hz : units L c = [])
    (ho : (edges L c i).length % 2 = 1) (hw : (edges L c i).length ≠ 3) :
    sum3 (fun v => debit (units L (child c i v)).length (live L (child c i v) j)) ≤
    sum3 (fun v => credit (units L (child c i v)).length (live L (child c i v) j)
      (slots L (child c i v) j)) := by
  have ha (v : Fin 3) := slot_all L (child c i v) j
  have ep := edge_pair L c i
  have ev := even_degrees h c hz i hi
  have eb := degree_bounds _ _ ep ev ho
  obtain ⟨ht,hp⟩ := weighted_degrees _ _ ep (fun b => isPair (axis b j))
  simp only [sum3] at ht ⊢
  simp only [slots,child_edges L c hz i hi] at ha ⊢
  exact line _ _ _ _ _ _ _ _ _ _ _ ho hw (eb 0) (eb 1) (eb 2) (ev 0) (ev 1) (ev 2)
    (deg_sum _ _ ep) (live_bit L _ _) (live_bit L _ _) (live_bit L _ _)
    (ha 0) (ha 1) (ha 2) ht (hp 0) (hp 1) (hp 2) (transverse h c i j hne hi hz)

def left (L : List (Box d)) (i j : Fin d) (c : Window d) :=
  wider L c i * debit (units L c).length (live L c j)
def right (L : List (Box d)) (i j : Fin d) (c : Window d) :=
  live L c i * credit (units L c).length (live L c j) (slots L c j) +
  debit (units L c).length (wider L c i) * (if j=i then 1 else 0)

theorem cross (P Q : Nat) (h : Double L) (i j : Fin d) :
    census P Q (left L i j) ≤ census P Q (right L i j) := by
  by_cases he : j = i
  · subst j
    apply census_mono; intro c
    have ht := live_bit L c i
    unfold left right debit
    split <;> simp <;> (try rcases (show live L c i = 0 ∨ live L c i = 1 by omega) with h'|h' <;> simp [h']) <;> grind
  apply grouped P Q i
  · intro c hc
    simp [left,wider,live,hc]
  · intro c hc
    by_cases hz : units L c = []
    · by_cases ho : (edges L c i).length % 2 = 1
      · by_cases hw : (edges L c i).length = 3
        · simp [left,wider,live_child L c i hc,child_good L c i hc,hz,hw,sum3]
        simp only [left,right,wider,live_child L c i hc,child_good L c i hc,
          hz,List.length_nil,ite_true,ite_false,hw,he,ho,Nat.sub_zero,Nat.one_mul,
          Nat.mul_zero,Nat.add_zero]
        exact along h c i j (Ne.symm he) hc hz ho hw
      have em : (edges L c i).length % 2 = 0 := by omega
      simp [left,wider,live_child L c i hc,hz,em,sum3]
    have hn : (units L c).length ≠ 0 := fun e => hz (List.length_eq_zero_iff.mp e)
    simp [left,wider,live_child L c i hc,hn,sum3]

end Ternary.Chart.Pine
