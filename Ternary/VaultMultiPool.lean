import Ternary.VaultMulti

/-! Exact overlap accounting and simultaneous compensation of many fibres. -/
namespace Ternary.Vault
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}

variable (P Q : Fin n → Window d → Prop) (f : Window d → Nat)

noncomputable def users (x : Window d) := sumI fun i => if P i x then 1 else 0

noncomputable def repeated (x : Window d) := f x * (users P x - 1)

theorem overlap :
    sumI (fun i => fund (P i) f) + fund (offPool P) f =
      census 1 1 f + census 1 1 (repeated P f) := by
  unfold fund
  rw [←census_sumI,←census_add,←census_add]
  apply congrArg (census 1 1);funext x
  have t (i) : (if P i x then f x else 0) = f x * (if P i x then 1 else 0) := by
    split <;> simp
  simp only [t,sumI_mul,repeated,users]
  by_cases q : ∃ i, P i x
  · obtain ⟨i,a⟩ := q
    have s : 1 ≤ sumI (fun j => if P j x then 1 else 0) := by
      simpa only [a,ite_true] using sumI_ge (fun j => if P j x then 1 else 0) i
    have no : ¬offPool P x := fun b => b ⟨i,a⟩
    rw [ite_eq_right no,Nat.add_zero,Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left (f x) s
    rw [Nat.mul_one] at this;omega
  have no (i) : ¬P i x := fun a => q ⟨i,a⟩
  simp [no,show offPool P x from q,sumI_zero]

variable {P Q} {r : Menu d}

theorem multi (h : Double L) (w : Five L) (ok : Safe L r)
    (P : Fin n → Window d → Prop) (sq : Separate Q) :
    720*4^d + 16*census 1 1 (single L) + base L +
      census 1 1 (refund L r) + fund (offPool P) (bank L r) +
      sumI (fun i => fund (P i) (bank L r)) ≤
    720*(2^d*L.length) + fund (offPool Q) (fee L r) +
      sumI (fun i => fund (Q i) (fee L r)) + census 1 1 (repeated P (bank L r)) := by
  have := vault h w ok
  have := overlap P (bank L r)
  have := funds Q sq (fee L r);omega

theorem settle (h : Double L) (w : Five L) (ok : Safe L r)
    (P : Fin n → Window d → Prop) (sq : Separate Q)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, Q i x)
    (gain : Nat)
    (budget : sumI (fun i => fund (Q i) (fee L r)) +
      census 1 1 (repeated P (bank L r)) + gain ≤ sumI (fun i => fund (P i) (bank L r))) :
    720*4^d + 16*census 1 1 (single L) + base L +
      census 1 1 (refund L r) + fund (offPool P) (bank L r) +
      gain + 360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  have line (x) : (if offPool Q x then fee L r x else 0) +
      360*Junction.large L x ≤ 360*Junction.charged L x := by
    by_cases e : 18 < Junction.bill L x
    · have no : ¬ offPool Q x := fun a => a (covers x e)
      simp [no,Junction.large,Junction.charged,e,show Junction.bill L x ≠ 0 by omega]
    simp only [Junction.large,Junction.charged,fee]
    (repeat' split) <;> omega
  have a := multi h w ok P sq
  have l := census_mono 1 1 line
  rw [census_add,census_mul,census_mul] at l
  unfold fund at a budget ⊢;omega

theorem settle_weighted (h : Double L) (w : Five L) (ok : Safe L r)
    (P : Fin n → Window d → Prop) (sq : Separate Q)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, Q i x)
    (gain : Nat)
    (budget : 420*sumI (fun i => fund (Q i) (fun _ => 1)) +
      60*sumI (fun i => fund (Q i) (peak L)) +
      census 1 1 (repeated P (bank L r)) + gain ≤
      420*sumI (fun i => fund (P i) (residue L)) +
      sumI (fun i => fund (P i) (idle L r)) +
      sumI (fun i => fund (Q i) (discount L r))) :
    720*4^d + 16*census 1 1 (single L) + base L +
      census 1 1 (refund L r) + fund (offPool P) (bank L r) +
      gain + 360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  apply settle h w ok P sq covers gain
  have a := sumI_mono (fun i => weighted L r (Q i))
  rw [sumI_add,sumI_add,sumI_mul,sumI_mul] at a
  have b := congrArg sumI (funext (fun i => available L r (P i)))
  rw [sumI_add,sumI_mul] at b
  omega

theorem local_settle (h : Double L) (w : Five L) (ok : Safe L r)
    (sp : Separate P) (sq : Separate Q)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ i, Q i x)
    (gain : Fin n → Nat)
    (budget : ∀ i, 420*fund (Q i) (fun _ => 1) + 60*fund (Q i) (peak L) + gain i ≤
      420*fund (P i) (residue L) + fund (P i) (idle L r) + fund (Q i) (discount L r)) :
    720*4^d + 16*census 1 1 (single L) + base L +
      census 1 1 (refund L r) + fund (offPool P) (bank L r) +
      sumI gain + 360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  apply settle_weighted h w ok P sq covers (sumI gain)
  have a := sumI_mono budget
  simp only [sumI_add,sumI_mul] at a
  have := overlap P (bank L r)
  have := funds P sp (bank L r)
  omega

theorem multi_strict (h : Double L) (w : Five L) (ok : Safe L r)
    (P : Fin n → Window d → Prop) (sq : Separate Q)
    (budget : fund (offPool Q) (fee L r) + sumI (fun i => fund (Q i) (fee L r)) +
      census 1 1 (repeated P (bank L r)) ≤ base L + census 1 1 (refund L r) +
      fund (offPool P) (bank L r) + sumI (fun i => fund (P i) (bank L r))) :
    2^d < L.length := by
  have := multi h w ok P sq
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Vault
