import Ternary.RingTightRigid

/-! A simultaneous discount for two exceptional axes. -/
namespace Ternary.Active.Refine.Foot.Offset.RingTight
open Chart Lower Corner Cascade Toll Toll.Contact RG Front HubTight
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}


def basic (t : Nat) :=
  if t=2 then 60 else if t=3 then 40 else if t=5 then 20 else 30

def fee (A : Fin d → Nat) : Schedule d := fun i _ t =>
  if A i ≠ 0 ∧ t=5 then 30 else basic t

noncomputable def cash (L : List (Box d)) (A : Fin d → Nat) : Return d :=
  fun i x => if spare L x < 10 then 0 else if A i=0 then 40 else 10

private theorem table : ∀ a b c : Fin 5,
    let p := a.val+1
    let q := b.val+1
    let v := c.val+1
    let s := 60/p + 60/q + 60/v
    50 ≤ s → s < 60 → 100 ≤ basic p + basic q + basic v := by
  decide +kernel

private theorem fees (h : Double L) (w : Five L) (A : Fin d → Nat) (u : serves L i x)
    (z : count L x = 0) :
    allAt i (draw L (fun _ => 100) i) x ≤
      allAt i (give L (fee A) 0 (cash L A) i) x := by
  apply charge h u z
  · intro a; rfl
  unfold cash
  by_cases lo : spare L x < 10
  · obtain ⟨p,a⟩ := pure_of_small z u lo
    have t := pure_receipts w p
    have c (v : Fin 3) := (Refine.weight w (keep u (some v))).2
    have row := table ⟨crowd L (put x i (some 0))-1,by have := c 0; omega⟩
      ⟨crowd L (put x i (some 1))-1,by have := c 1; omega⟩
      ⟨crowd L (put x i (some 2))-1,by have := c 2; omega⟩
    simp only [Nat.sub_add_cancel (c 0).1,Nat.sub_add_cancel (c 1).1,Nat.sub_add_cancel (c 2).1] at row
    simp only [sum3,(Refine.weight w (keep u _)).1] at t
    have f (n : Nat) : basic n ≤ fee A i x n := by
      unfold fee; split
      · rename_i r; rw [r.2]; decide
      exact Nat.le_refl _
    have g (v : Fin 3) : count L (put x i (some v)) = 2 := pos_of_pure p v
    simp only [allAt,sum4,sum3,←p.2.1,put_back,z,g,lo,ite_true,reduceCtorEq,ite_false,
      Nat.zero_mul,Nat.add_zero]
    have := f (crowd L (put x i (some 0))); have := f (crowd L (put x i (some 1)))
    have := f (crowd L (put x i (some 2)))
    omega
  obtain ⟨p,q,v,g,_,_,_,_,_,_,_,_,_,_,r⟩ := data h w u z
  rw [r]
  have f (t : Nat) : 20 ≤ fee A i x t ∧ (A i ≠ 0 → 30 ≤ fee A i x t) := by
    unfold fee basic; (repeat' split) <;> omega
  have := f p; have := f q; have := f v
  rw [ite_eq_right lo]; split <;> omega

private theorem pos (w : Five L) (A : Fin d → Nat) (lim : sumI A ≤ 2)
    (n : count L y ≠ 0) :
    90*single L y + sumI (fun k => give L (fee A) 0 (cash L A) k y) ≤ 120 := by
  rw [issue _ _ _ n,Nat.zero_mul,Nat.zero_mul,Nat.add_zero]
  let t := crowd L y
  let bonus := if t=5 then 10 else 0
  have r (k) : fee A k y t * vote L y k ≤ basic t * vote L y k + bonus * A k := by
    by_cases e : t=5
    · simp [fee,e,basic,bonus,vote]; (repeat' split) <;> omega
    simp [fee,e]
  have a := sumI_mono r
  rw [sumI_add,sumI_mul,sumI_mul] at a
  change _ ≤ basic t * t + bonus * sumI A at a
  have cap : t ≤ 5 := Carrier.cap w y
  change _ + sumI (fun k => fee A k y t * vote L y k) ≤ _
  change 90*(if 0 < count L y ∧ t ≤ 1 then 1 else 0) + _ ≤ _
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 by omega) with f|f|f|f|f|f <;>
    simp [bonus,f,basic,show 0<count L y by omega] at a ⊢ <;> omega

private theorem discount (h : Double L) (w : Five L) (s : Island L K a i)
    (A : Fin d → Nat) (lim : sumI A ≤ 2) (F : Nat) (low : F=10 ∨ F=40)
    (act : ∀ y k, K y ≠ 0 → count L y = 0 → serves L k y → 10 ≤ spare L y →
       A k ≠ 0 ∨ 40 ≤ F) :
    100*subtotal K (emptyAt L) + 90*subtotal K (single L) +
       60*subtotal K (multiple L) ≤
    120*subtotal K (occupied L) + F*subtotal K (miss L) := by
  have b := pooled_on s.closed _ _ _ _ (fun _ _ g z => fees h w A g z)
  have point (y) (p : K y ≠ 0) :
      100*emptyAt L y + 90*single L y + 60*multiple L y +
      sumI (fun k => give L (fee A) 0 (cash L A) k y) ≤
      120*occupied L y + F*miss L y + sumI (fun k => draw L (fun _ => 100) k y) := by
    by_cases z : count L y = 0
    · obtain ⟨k,g⟩ := live_at h z
      have one := (crowd_size w g).1
      rw [Front.take _ z]
      simp [occupied,emptyAt,single,multiple,z]
      by_cases m : 10 ≤ spare L y
      · have q (l) : give L (fee A) 0 (cash L A) l y ≤ min F 40 * vote L y l := by
          by_cases a : serves L l y
          · have := act y l p z a m
            simp [give,cash,z,vote,a,show ¬spare L y < 10 by omega];split <;> omega
          simp [give,vote,a]
        have t := sumI_mono q
        rw [sumI_mul] at t
        change _ ≤ min F 40 * crowd L y at t
        rw [show miss L y=1 from ite_eq_left m]
        by_cases e : crowd L y=1
        · rw [e,Nat.mul_one] at t; simp [e];omega
        have := Nat.mul_le_mul_right (crowd L y) (show min F 40 ≤ 40 by omega)
        by_cases v : 40 ≤ F
        · split <;> omega
        have := Nat.mul_le_mul_right (crowd L y) (show min F 40 ≤ 10 by
          omega)
        split <;> omega
      have q (l) : give L (fee A) 0 (cash L A) l y = 0 := by
        simp [give,cash,z,show spare L y < 10 by omega]
      rw [funext q,sumI_zero];split <;> omega
    have f := pos w A lim z
    simp [emptyAt,occupied,multiple,z]; omega
  have v := census_mono 1 1 (fun y =>
    show K y * (100*emptyAt L y + 90*single L y + 60*multiple L y +
        sumI fun k => give L (fee A) 0 (cash L A) k y) ≤
      K y * (120*occupied L y + F*miss L y + sumI fun k => draw L (fun _ => 100) k y) from by
        by_cases p : K y = 0
        · simp [p]
        exact Nat.mul_le_mul_left _ (point y p))
  simp only [Nat.mul_add,Nat.mul_left_comm (K _) 100,Nat.mul_left_comm (K _) 90,
    Nat.mul_left_comm (K _) 120,Nat.mul_left_comm (K _) 60,Nat.mul_left_comm (K _) F,
    census_add,census_mul] at v
  unfold subtotal at *
  dsimp only at b
  omega


/-- With two or fewer exceptional holes and no multiple, the extra
degree-five share can be directed to every exceptional axis at once. -/
theorem tariffs (h : Double L) (w : Five L) (s : Island L K a i) :
    10*subtotal K (miss L) ≤ subtotal K (spare L) ∧
    100*subtotal K (emptyAt L) + 90*subtotal K (single L) + 60*subtotal K (multiple L) ≤
      120*subtotal K (occupied L) + 40*subtotal K (miss L) ∧
    (subtotal K (multiple L)=0 → subtotal K (miss L) ≤ 2 →
      100*subtotal K (emptyAt L) + 90*subtotal K (single L) ≤
        120*subtotal K (occupied L) + 10*subtotal K (miss L)) := by
  constructor
  · unfold subtotal;rw [←census_mul];apply census_mono;intro x
    rw [Nat.mul_left_comm];apply Nat.mul_le_mul_left; unfold miss;split <;> omega
  constructor
  · exact discount h w s (fun _ => 0) (by rw [sumI_zero];decide) 40 (by decide)
      (fun _ _ _ _ _ _ => Or.inr (Nat.le_refl _))
  intro m b
  let t (j) (x) := K x * miss L x * vote L x j
  let A (j) := census 1 1 (t j)
  have cap : sumI A ≤ 2 := by
    refine Nat.le_trans ?_ b
    unfold A;rw [←census_sumI 1 1 t]
    apply census_mono;intro x
    simp only [t,sumI_mul]
    change K x * miss L x * crowd L x ≤ K x * miss L x
    by_cases n : K x=0
    · simp [n]
    by_cases z : count L x=0
    · have v := point_lower (fun x => K x * multiple L x) x
      change _ ≤ subtotal K (multiple L) at v
      rw [m,show K x=1 by have := s.binary x;omega,Nat.one_mul] at v
      simp [multiple,z] at v
      exact Nat.le_trans (Nat.mul_le_mul_left _ (show crowd L x ≤ 1 by omega)) (Nat.le_of_eq (Nat.mul_one _))
    have c := account L x
    simp [emptyAt,z] at c
    simp [miss,c.1]
  have q := discount h w s A cap 10 (by decide)
    (by
      intro y k n z g r
      left
      have u := point_lower (t k) y
      change _ ≤ A k at u
      simp [t,miss,r,vote,g] at u
      omega)
  rw [m,Nat.mul_zero,Nat.add_zero] at q
  exact q

end Ternary.Active.Refine.Foot.Offset.RingTight
