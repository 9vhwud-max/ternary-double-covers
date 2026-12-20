import Ternary.ContactMoment

/-! Component bounds in every dimension from an integral contact moment.
In the cap only holes and the lines serving them matter. -/
namespace Ternary.Active.Refine
open Lower Chart
variable {d : Nat} {L : List (Box d)} {s k b : Nat}

def localSize (L : List (Box d)) (s : Nat) :=
  ∀ c i, count L c = 0 → serves L i c → crowd L c + sumI (rival L i c) ≤ s

theorem size_of_block (w : ∀ i, sumI (component L i) ≤ s) : localSize L s := by
  intro c i _ hi
  rw [Nat.add_comm]
  exact Nat.le_trans (joint_count hi) (w i)

private theorem bound_row (w : localSize L s) {c : Window d} (z : count L c = 0)
    {i : Fin d} (hi : serves L i c) :
    allAt i (fun v => occupied L v * crowd L v) c ≤ 2*s+crowd L c := by
  have e := w c i z hi
  have a := pressure c hi z
  have eq : crowd L = fun v => occupied L v * crowd L v + emptyAt L v * crowd L v := by
    funext v; unfold occupied emptyAt; split <;> simp
  have de : allAt i (crowd L) c = allAt i (fun v => occupied L v * crowd L v) c +
      allAt i (fun v => emptyAt L v * crowd L v) c := by
    conv => lhs; rw [eq]
    simp only [allAt,sum4,sum3]; omega
  obtain ⟨_,_,_,_,_,u⟩ := arrange (fun _ => 0) (axis c i)
  have low : crowd L c ≤ allAt i (fun v => emptyAt L v * crowd L v) c := by
    unfold allAt; rw [←u,put_back]; simp [emptyAt,z]
  omega

private theorem contact_cap (h : Double L) (w : localSize L s) (c : Window d)
    (z : count L c = 0) :
    1 ≤ crowd L c ∧ crowd L c ≤ s ∧ contactSum L c ≤ (2*s+crowd L c)*crowd L c := by
  obtain ⟨i,hi⟩ := live_at h z
  have row (j : Fin d) : allAt j (fun v => occupied L v * crowd L v) c * vote L c j ≤
      (2*s+crowd L c)*vote L c j := by
    by_cases hj : serves L j c
    · exact Nat.mul_le_mul_right _ (bound_row w z hj)
    simp [vote,hj]
  have a := sumI_mono row
  rw [sumI_mul] at a
  refine ⟨Nat.le_trans (by simp [vote,hi]) (sumI_ge (vote L c) i),
    Nat.le_trans (Nat.le_add_right _ _) (w c i z hi),?_⟩
  simpa only [contactSum,contactsAt,emptyAt,z,ite_true,Nat.one_mul,crowd] using a

noncomputable def vacancy (L : List (Box d)) (s : Nat) (c : Window d) :=
  emptyAt L c * ((2*s+crowd L c)*crowd L c - contactSum L c)

noncomputable def multiCost (L : List (Box d)) (b : Nat) (c : Window d) :=
  emptyAt L c * ((crowd L c - 1)*(b - crowd L c))

noncomputable def lossBudget (L : List (Box d)) (k s b : Nat) :=
  census 1 1 (costGap L k) + census 1 1 (vacancy L s) + census 1 1 (multiCost L b)

private theorem rearrange {t x : Nat} (lo : 1 ≤ t) (hi : t ≤ b)
    (cap : x ≤ (2*s+t)*t) (e : b+2*s+1 = 6*k+3) :
    b + ((2*s+t)*t - x) + (t-1)*(b-t) + x = (6*k+3)*t := by
  rw [←e]
  have := Nat.sub_add_cancel cap
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le lo
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hi
  rw [show t-1=u by omega,show b-t=v by omega]
  grind

theorem exact_budget (h : Double L) (w : localSize L s)
    (bs : s ≤ b) (e : b+2*s+1 = 6*k+3) :
    b * holes L + lossBudget L k s b = k*(k+1) * filled L := by
  have line (c : Window d) :
      b*emptyAt L c + vacancy L s c + multiCost L b c + contactSum L c =
      (6*k+3)*(emptyAt L c * crowd L c) := by
    by_cases z : count L c = 0
    · obtain ⟨a,f,g⟩ := contact_cap h w c z
      simp only [vacancy,multiCost,emptyAt,z,ite_true,Nat.mul_one,Nat.one_mul]
      exact rearrange a (Nat.le_trans f bs) g e
    simp [vacancy,multiCost,contactSum,contactsAt,emptyAt,z]
  have a := congrArg (census 1 1) (funext line)
  rw [census_add,census_add,census_add,census_mul,census_mul] at a
  have := moment h k
  unfold holes lossBudget; omega

theorem integral_bound (h : Double L) (w : localSize L s)
    (bs : s ≤ b) (e : b+2*s+1 = 6*k+3) :
    2*b*4^d + 2*lossBudget L k s b ≤ (b+k*(k+1))*(2^d*L.length) := by
  have u := exact_budget h w bs e
  obtain ⟨a,m⟩ := Dispatch.mass h
  have := Nat.mul_le_mul_left (b+k*(k+1)) m
  rw [←a]
  grind

theorem integral_scc (h : Double L) (w : ∀ i, sumI (component L i) ≤ s)
    (bs : s ≤ b) (e : b+2*s+1 = 6*k+3) :
    2*b*2^d ≤ (b+k*(k+1))*L.length := by
  have a := integral_bound h (size_of_block w) bs e
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  rw [Nat.mul_assoc (2*b),←Nat.mul_pow,Nat.mul_assoc _ L.length,Nat.mul_comm L.length]
  exact Nat.le_trans (Nat.le_add_right _ _) a

theorem six_components (h : Double L) (w : ∀ i, sumI (component L i) ≤ 6) :
    14*2^d ≤ 17*L.length := by
  have := integral_scc (b:=14) (k:=4) h w (by decide) (by decide)
  omega

theorem five_defect (h : Double L) (w : Five L) (small : L.length < 2^d) :
    lossBudget L 3 5 10 < 2*holes L := by
  have u := exact_budget (s:=5) (b:=10) (k:=3) h (size_of_block w) (by decide) (by decide)
  obtain ⟨a,m⟩ := Dispatch.mass h
  have t := Nat.mul_lt_mul_of_pos_left small (Nat.two_pow_pos d)
  rw [←Nat.mul_pow] at t
  change 2^d*L.length < 4^d at t
  omega

def pivot (s : Nat) := (2*s+1)/3
def coefficient (s : Nat) := 6*pivot s+2-2*s

theorem tuned (h : Double L) (w : localSize L s) :
    2*coefficient s*2^d ≤ (coefficient s+pivot s*(pivot s+1))*L.length := by
  have bs : s ≤ coefficient s := by unfold coefficient pivot; omega
  have e : coefficient s+2*s+1 = 6*pivot s+3 := by unfold coefficient pivot; omega
  have a := integral_bound h w bs e
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  rw [Nat.mul_assoc (2*coefficient s),←Nat.mul_pow,Nat.mul_assoc _ L.length,Nat.mul_comm L.length]
  exact Nat.le_trans (Nat.le_add_right _ _) a

theorem improvement (s : Nat) :
    2*coefficient s*(s+5) = 9*(coefficient s + pivot s*(pivot s+1)) +
      (if (2*s+1)%3 = 0 then 0 else 2) := by
  have e : coefficient s+2*s+1 = 6*pivot s+3 := by unfold coefficient pivot; omega
  have f : 2*s+1 = 3*pivot s + (2*s+1)%3 := by unfold pivot; omega
  have t : coefficient s = 3*pivot s+(3-(2*s+1)%3) := by omega
  have aux : ∀ a : Fin 3, (3-a.val)*a.val = if a.val=0 then 0 else 2 := by decide
  have z := aux ⟨(2*s+1)%3,by omega⟩
  have u : (3-(2*s+1)%3)+(2*s+1)%3 = 3 := by omega
  change (3-(2*s+1)%3)*((2*s+1)%3) = _ at z
  have key : coefficient s * (2*s+1) = 9*(pivot s*(pivot s+1)) +
      (if (2*s+1)%3=0 then 0 else 2) := by
    conv => lhs; rw [t,f]
    rw [←z]
    have h := congrArg (fun v => 3*pivot s*v) u
    grind
  rw [Nat.mul_add] at key
  rw [Nat.mul_add,Nat.mul_add 9]
  grind

end Ternary.Active.Refine
