import Ternary.GateSixPair

namespace Ternary.Active.Refine.Cascade.GateSix
open Lower Chart Relax
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {r : Nat} {x : Window d}

private theorem table : ∀ s t : Fin 7, 1 ≤ t.val → t.val ≤ s.val →
    69*(s.val*s.val) ≤ 117*(t.val*s.val+(s.val-t.val)*t.val) + 78*t.val +
      (if t.val=1 then 45 else 0)*((s.val-t.val)*(s.val-t.val)) := by decide

private theorem right (f : Fin d → Nat) (a : Nat) :
    sumI (fun i => f i * a) = sumI f * a := by
  simp only [Nat.mul_comm _ a,sumI_mul]

private theorem enough (w : Six L) (f : Front L r x) (t : Two L x) :
    69*(sumI (slot L r)*sumI (slot L r)) ≤ sumI (fun i => sumI (score L r x i)) := by
  obtain ⟨i,e,p⟩ := f
  let s := sumI (slot L r)
  let h := sumI (hit L r x)
  let m := sumI (miss L r x)
  have sz : s ≤ 6 := by
    apply Nat.le_trans _ (w i); apply sumI_mono; intro j
    unfold slot; split
    · rename_i g; simp [component,same_component (e.trans g.symm)]
    exact Nat.zero_le _
  have low : 1 ≤ h := Nat.le_trans (by simp [hit,slot,e,p.2.1]) (sumI_ge (hit L r x) i)
  have sub : h + m = s := by
    unfold h m s; rw [←sumI_add]
    apply congrArg sumI; funext j; unfold hit miss; split <;> omega
  have late (u : h = 1) : Later L r x := by
    apply Classical.byContradiction; intro no
    obtain ⟨j,k,o,y,ne⟩ := t
    have eq (v) (g : field L v x % 2 = 1) : rank L v = r := by
      have := p.2.2 v trivial g
      have : ¬r < rank L v := fun a => no ⟨v,a,g⟩
      omega
    have b (v) : (if v=j then 1 else 0)+(if v=k then 1 else 0) ≤ hit L r x v := by
      by_cases a : v=j
      · subst v; simp [hit,slot,eq j o,o,ne]
      by_cases l : v=k
      · subst v; simp [hit,slot,eq k y,y,a]
      simp [a,l]
    have a := sumI_mono b
    rw [sumI_add,sumI_delta,sumI_delta] at a
    change 1+1 ≤ h at a; omega
  have val (i) : sumI (score L r x i) =
      117*(hit L r x i*s + miss L r x i*h) + 78*hit L r x i +
      (if Later L r x then 45 else 0)*(miss L r x i*m) := by
    unfold score s h m
    simp only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one]
  rw [funext val,sumI_add,sumI_add,sumI_mul,sumI_mul,sumI_mul,sumI_add,right,right,right]
  have a := table ⟨s,by omega⟩ ⟨h,by omega⟩ low (show h ≤ s by omega)
  dsimp only at a
  rw [show s-h=m by omega] at a
  change 69*(s*s) ≤ 117*(h*s+m*h)+78*h+(if Later L r x then 45 else 0)*(m*m)
  by_cases q : h=1
  · rw [ite_eq_left (late q)]; rw [ite_eq_left q] at a; exact a
  rw [ite_eq_right q,Nat.zero_mul,Nat.add_zero] at a
  exact Nat.le_trans a (Nat.le_add_right _ _)

private theorem row (cov : Double L) (w : Six L) (st : Fixed L K)
    (two : ∀ x, K x ≠ 0 → count L x = 0 → Two L x) (r : Nat) :
    69*subtotal (sector L K r) (emptyAt L) ≤ 65*subtotal (sector L K r) (occupied L) := by
  by_cases e : ∃ i, rank L i = r
  · obtain ⟨i,e⟩ := e
    let m := sumI (slot L r)
    have sz : 1 ≤ m := Nat.le_trans (by simp [slot,e]) (sumI_ge (slot L r) i)
    let U := sector L K r
    let F (i j) (x) := U x * (emptyAt L x * score L r x i j)
    have per (i) : census 1 1 (fun x => sumI (fun j => F i j x)) ≤
        slot L r i*m*(65 * subtotal U (occupied L)) := by
      have b := sumI_mono (sample cov w st r i)
      rw [right,sumI_mul] at b
      rw [census_sumI 1 1 (F i)]
      exact b
    have all := sumI_mono per
    rw [←census_sumI 1 1 (fun i x => sumI (fun j => F i j x)),right,right] at all
    have cost (x) : (m*m*69)*(U x * emptyAt L x) ≤ sumI (fun i => sumI (fun j => F i j x)) := by
      by_cases p : Front L r x
      · by_cases z : count L x = 0
        · by_cases q : K x = 0
          · simp [U,sector,p,q]
          have a := Nat.mul_le_mul_left (U x * emptyAt L x) (enough w p (two x q z))
          simp only [F,sumI_mul]
          simpa only [m,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using a
        simp [emptyAt,z]
      simp [U,sector,p]
    have b := census_mono 1 1 cost
    rw [census_mul] at b
    have a := Nat.le_trans b all
    rw [Nat.mul_assoc (m*m)] at a
    exact Nat.le_of_mul_le_mul_left a (Nat.mul_pos sz sz)
  have no (x) : ¬Front L r x := by rintro ⟨i,h,_⟩; exact e ⟨i,h⟩
  simp [subtotal,sector,no,census_const]

private noncomputable def height (L : List (Box d)) := sumI (rank L)+1

private theorem scan (K : Window d → Nat) (x : Window d) :
    sumI (fun j : Fin (height L) => sector L K j.val x) ≤ K x ∧
    ((∃ i, field L i x % 2 = 1) →
      sumI (fun j : Fin (height L) => sector L K j.val x) = K x) := by
  by_cases a : ∃ i, field L i x % 2 = 1
  · obtain ⟨i,o⟩ := a
    obtain ⟨t,p⟩ := locate (L:=L) (A:=fun _ => True) (x:=x) ⟨i,trivial,o⟩
    let k : Fin (height L) := ⟨rank L t,Nat.lt_succ_of_le (sumI_ge (rank L) t)⟩
    have iff (j : Fin (height L)) : Front L j.val x ↔ j=k := by
      constructor
      · rintro ⟨v,e,q⟩
        apply Fin.ext
        rw [←e]
        exact Nat.le_antisymm (q.2.2 _ trivial p.2.1) (p.2.2 _ trivial q.2.1)
      rintro rfl
      exact ⟨t,rfl,p⟩
    have eq (j : Fin (height L)) : sector L K j.val x = K x * (if j=k then 1 else 0) := by
      simp only [sector,iff]; split <;> simp
    rw [funext eq,sumI_mul,sumI_delta,Nat.mul_one]
    simp
  have no (r) : ¬Front L r x := by rintro ⟨i,_,p⟩; exact a ⟨i,p.2.1⟩
  simp [sector,no,a,sumI_zero]

theorem ratio (cov : Double L) (w : Six L) (st : Fixed L K)
    (two : ∀ x, K x ≠ 0 → count L x = 0 → Two L x) :
    69*subtotal K (emptyAt L) ≤ 65*subtotal K (occupied L) := by
  let F (j : Fin (height L)) := sector L K j.val
  let Z := emptyAt L
  have q := sumI_mono (fun j : Fin (height L) => row cov w st two j.val)
  unfold subtotal at q ⊢
  rw [sumI_mul,sumI_mul,←census_sumI 1 1 (fun j x => F j x * Z x),
    ←census_sumI 1 1 (fun j x => F j x * occupied L x)] at q
  have h (x) : sumI (fun j => F j x * Z x) = K x * Z x := by
    by_cases z : count L x = 0
    · obtain ⟨i,_,o⟩ := starred cov z
      have a : sumI (fun j => F j x) = K x := (scan (L:=L) K x).2 ⟨i,o⟩
      rw [right,a]
    simp [Z,emptyAt,z,sumI_zero]
  rw [funext h] at q
  apply Nat.le_trans q
  apply Nat.mul_le_mul_left
  apply census_mono
  intro x; rw [right]
  exact Nat.mul_le_mul_right _ (scan K x).1

theorem joint (cov : Double L) (w : Six L) (st : Fixed L K)
    (two : ∀ x, K x ≠ 0 → count L x = 0 → Two L x) :
    69 * census 1 1 K + 134 * subtotal K (Outer.high L) ≤ 67 * subtotal K (count L) := by
  have := ratio cov w st two
  have := mass cov K
  have := volume L K
  omega

end Ternary.Active.Refine.Cascade.GateSix
