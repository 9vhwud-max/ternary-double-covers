import Ternary.SanderlingCompare

namespace Ternary.Sanderling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Merganser
variable {d a b r t k : Nat} {U V f g : Weight d}

/-! One exceptional set for a family of tests. -/

section
variable {F : List (Weight d)} {L : List (Box d)}
def testing (F : List (Weight d)) := ∀ f∈F, Lip f

def pass (F : List (Weight d)) (w : Nat) (B : Box d) :=
  F.all (fun f => decide (close w f B))
def select (F : List (Weight d)) (w : Nat) (L : List (Box d)) :=
  L.filter (pass F w)

def erased (F : List (Weight d)) (w : Nat) (L : List (Box d)) (x : Window d) :=
  if (units L x).all (pass F w) then 0 else 1

theorem faithful (F : List (Weight d)) (w : Nat) (L : List (Box d)) :
    Loon.CoversAway L (select F w L) (erased F w L) := by
  intro v hv
  have hf : (units L v).filter (pass F w) = units L v := by
    apply List.filter_eq_self.mpr
    apply List.all_eq_true.mp
    simpa [erased] using hv
  rw [←hf]
  unfold select units
  simp only [List.filter_filter]
  apply List.filter_congr
  intro b _
  rw [Bool.and_comm]

def losses (F : List (Weight d)) (t : Nat) (x : Window d) :=
  total F (fun f => tail t (uniform d) f x)
def charges (F : List (Weight d)) (t : Nat) (L : List (Box d)) (x : Window d) :=
  total F (fun f => total L (fun B => marked B x*tail t (marked B) f x))
def fence (F : List (Weight d)) (t : Nat) (L : List (Box d)) :=
  Redpoll.canopy (losses F t) (charges F t L)

theorem protect (ht : testing F) (t : Nat) (L : List (Box d)) :
    Parula.Shadow (erased F (2*t+1) L) (fence F t L) := by
  apply Redpoll.shadow_union
  · intro v; unfold erased; split <;> omega
  intro v hv
  have hh : ¬ (∀ B ∈ units L v, ∀ f ∈ F, close (2*t+1) f B) := by
    intro h
    have he : (units L v).all (pass F (2*t+1))=true := by simpa [pass] using h
    simp [erased,he] at hv
  obtain ⟨B,hB⟩ := Classical.not_forall.mp hh
  obtain ⟨hb,hB⟩ := Classical.not_imp.mp hB
  obtain ⟨f,hf⟩ := Classical.not_forall.mp hB
  obtain ⟨hm,hf⟩ := Classical.not_imp.mp hf
  rcases either (x:=v) (ht f hm) hf with ⟨hx,hi⟩|hx
  · have hl (x : Window d) : tail t (uniform d) f x ≤ losses F t x :=
      total_at (fun g => tail t (uniform d) g x) hm
    exact Or.inl ⟨Nat.lt_of_lt_of_le hx (hl _),fun i => Nat.lt_of_lt_of_le (hi i) (hl _)⟩
  · right
    simp only [units,List.mem_filter,decide_eq_true_eq] at hb
    unfold charges
    have hc : 0<marked B v*tail t (marked B) f v := by simp [marked,hb.2,hx]
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hc
      (total_at (fun C => marked C v*tail t (marked C) f v) hb.1))
      (total_at (fun g => total L (fun C => marked C v*tail t (marked C) g v)) hm)
end

/-! A family of tests costs only a logarithm in the common radius. -/

section
variable {F : List (Weight d)}

theorem budget (ht : testing F) (ha : 0<a) (hd : d≤a^2*k) (L : List (Box d)) :
    2^k*census 1 1 (fence F (2*a*(k+1)) L) ≤
      F.length*(4^d+(1+5*d)*(2^d*L.length)) := by
  let w := 2*a*(k+1)
  have h1 : 2^k*census 1 1 (losses F w) ≤ 4^d*F.length := by
    unfold losses
    rw [census_list 1 1 F (fun v f => tail w (uniform d) f v),←total_scale,←total_const F]
    exact total_le _ _ _ (fun f hf => ambient (ht f hf) ha hd)
  have h2 : 2^k*census 1 1 (charges F w L) ≤ (2^d*L.length)*F.length := by
    unfold charges
    rw [census_list 1 1 F (fun v f => total L (fun B =>
      marked B v*tail w (marked B) f v)),←total_scale,←total_const F]
    apply total_le
    intro f hf
    rw [census_total,←total_scale,←total_const L]
    exact total_le _ _ _ (fun B _ => conditional (ht f hf) ha hd B)
  have h3 := Nat.mul_le_mul_right (1+5*d) h2
  have h4 := Nat.mul_le_mul_left (2^k) (Redpoll.canopy_bound (losses F w) (charges F w L))
  change 2^k*census 1 1 (fence F w L) ≤ _
  unfold fence
  grind

theorem cost {C H : Nat} (ht : testing F) (ha : 0<a) (hd : d≤a^2*k)
    {L : List (Box d)} (hm : (1+5*d)*L.length≤C*2^d)
    (hk : H*F.length*(1+C)≤2^k) :
    H*census 1 1 (fence F (2*a*(k+1)) L) ≤ 4^d := by
  have := Nat.mul_le_mul_left H (budget ht ha hd L)
  have := Nat.mul_le_mul_left (H*F.length*2^d) hm
  have := Nat.mul_le_mul_right (2^d*2^d) hk
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^k from Nat.pow_pos (by decide))
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at *
  grind

/-- The family can be chosen after seeing the cover. Only its
cardinality enters the cost and no independence is required. -/
theorem simultaneous {p q : Nat} (hp : p*131<q*3186) :
    ∃ D H : Nat, ∀ {n a k C : Nat} {G : List (Weight n)} {X : List (Box n)},
      D≤n → Double X → testing G → 0<a → n≤a^2*k →
      (1+5*n)*X.length≤C*2^n → H*G.length*(1+C)≤2^k →
      p*2^n ≤ q*n*(select G (4*a*(k+1)+1) X).length := by
  obtain ⟨D,H,hh⟩ := Parula.deletion (show (132*p+1)*131 < (132*q)*3186 by omega)
  refine ⟨D,H,?_⟩
  intro n a k C G X hd cov ht ha hw hm hk
  have h := hh hd cov (faithful G _ X) (protect ht (2*a*(k+1)) X)
  have he := cost ht ha hw hm hk
  rw [show 2*(2*a*(k+1))+1 = 4*a*(k+1)+1 by grind] at h
  rw [show 4^n=2^n*2^n by rw [←Nat.mul_pow]] at h he
  apply Nat.le_of_mul_le_mul_left _
    (show 0<132*2^n from Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  grind
end

/-! An explicit radius for a common family of arbitrary tests. -/

section
/-- No ceil or square-root functions are needed: k ≤ d guarantees
a witness whose radius squared is at most 324 d k. -/
theorem radius (hk : 0<k) (hd : k≤d) :
    ∃ a : Nat, 0<a ∧ d≤a^2*k ∧ (4*a*(k+1)+1)^2 ≤ 324*d*k := by
  obtain ⟨r,hr,hg⟩ := Redpoll.ceiling (d/k)
  have hh : 1≤r := by
    by_cases h : r=0
    · have := Nat.le_div_iff_mul_le hk |>.mpr (show 1*k≤d by omega)
      simp [h] at hg
      omega
    omega
  have hb := (Nat.le_div_iff_mul_le hk).mp hr
  have hu : d<(r+1)^2*k := (Nat.div_lt_iff_lt_mul hk).mp hg
  have he : (r+1)^2≤4*r^2 := by
    have := Nat.pow_le_pow_left (show r+1≤2*r by omega) 2
    grind
  have hp : (r+1)^2*k ≤ 4*d := by
    have := Nat.mul_le_mul_right k he
    grind
  refine ⟨r+1,by omega,by omega,?_⟩
  have hy : 4*(r+1)*(k+1)+1 ≤ 9*(r+1)*k := by
    have hh : r+1≤(r+1)*k := Nat.le_mul_of_pos_right _ hk
    grind
  have := Nat.pow_le_pow_left hy 2
  have := Nat.mul_le_mul_right (81*k) hp
  grind

theorem root_radius {p q : Nat} (hp : p*131<q*3186) :
    ∃ D H : Nat, ∀ {n k C : Nat} {G : List (Weight n)} {X : List (Box n)},
      D≤n → Double X → testing G → 0<k → k≤n →
      (1+5*n)*X.length≤C*2^n → H*G.length*(1+C)≤2^k →
      ∃ w : Nat, w^2≤324*n*k ∧ p*2^n ≤ q*n*(select G w X).length := by
  obtain ⟨D,H,hh⟩ := simultaneous hp
  refine ⟨D,H,?_⟩
  intro n k C G X hd cov ht h0 hu hm hk
  obtain ⟨a,ha,hb,hc⟩ := radius h0 hu
  exact ⟨_,hc,hh hd cov ht ha hb hm hk⟩
end

end Ternary.Sanderling
