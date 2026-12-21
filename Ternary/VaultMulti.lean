import Ternary.FoldPool

/-! Actual congestion prices, unspent heavy credit and local bill counts.
No bound on the union of the active components. -/
namespace Ternary.Vault
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {x y : Window d}


structure Menu (d : Nat) where
  a : Window d → Nat
  b : Window d → Nat
  v : Window d → Nat
  c : Window d → Nat

variable (L : List (Box d)) (r : Menu d)

noncomputable def spend (y : Window d) :=
  r.a y * sharing L y + r.b y * customers L y +
    r.v y * buyers4 L y + r.c y * buyers5 L y

def Safe := ∀ y, spend L r y ≤ 1080 * dark L y

noncomputable def load (y : Window d) :=
  sharing L y + 30 * customers L y + 12 * buyers4 L y + 36 * buyers5 L y

/-- The input is any retained portion of the 1080 per heavy site. -/
noncomputable def menu (u : Window d → Nat) : Menu d :=
  ⟨fun y => u y / load L y,fun y => 30*u y / load L y,
   fun y => 12*u y / load L y,fun y => 36*u y / load L y⟩

theorem menu_le (u : Window d → Nat) (y : Window d) :
    spend L (menu L u) y ≤ u y := by
  let k := load L y
  by_cases h : k = 0
  · simp [spend,menu,show load L y = 0 from h]
  have term (a b : Nat) : (a / k * b) * k ≤ a * b := by
    rw [Nat.mul_right_comm];exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self a k)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
  unfold spend
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul]
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (term (u y) (sharing L y)) (term (30*u y) (customers L y)))
    (term (12*u y) (buyers4 L y))) (term (36*u y) (buyers5 L y))) ?_
  simp only [k,load,Nat.mul_add, Nat.mul_comm 30 (u y),Nat.mul_comm 12 (u y),
    Nat.mul_comm 36 (u y),Nat.mul_assoc,Nat.le_refl]

theorem menu_safe (u : Window d → Nat) (cap : ∀ y, u y ≤ 1080 * dark L y) :
    Safe L (menu L u) := fun y => Nat.le_trans (menu_le L u y) (cap y)

noncomputable def paid := outgo L r.a r.b r.v r.c

noncomputable def fee (x : Window d) := 20 * Junction.bill L x - paid L r x

noncomputable def refund (x : Window d) := paid L r x - 20 * Junction.bill L x

noncomputable def discount (x : Window d) := min (20 * Junction.bill L x) (paid L r x)

noncomputable def idle (y : Window d) := 1080 * dark L y - spend L r y

noncomputable def bank (y : Window d) := 420 * residue L y + idle L r y

noncomputable def base :=
  560*census 1 1 (free L) + 240*census 1 1 (Junction.high L) +
    20*census 1 1 (Junction.spare L)

theorem balance : census 1 1 (paid L r) = census 1 1 (spend L r) := by
  unfold paid outgo spend
  rw [census_add,census_add,census_add,reverse_paths,
    flip_sum (fun x y => r.b y * weighted L y x),
    flip_sum (fun x y => r.v y * fourth L y x),
    flip_sum (fun x y => r.c y * fifth L y x)]
  simp only [census_mul,census_add]
  rfl

variable {L r}

theorem vault (h : Double L) (w : Five L) (ok : Safe L r) :
    720*4^d + 16*census 1 1 (single L) + base L +
      census 1 1 (bank L r) + census 1 1 (refund L r) ≤
    720*(2^d*L.length) + census 1 1 (fee L r) := by
  have u (y) : bank L r y + spend L r y = 420*residue L y + 1080*dark L y := by
    unfold bank idle;rw [Nat.add_assoc,Nat.sub_add_cancel (ok y)]
  have v (x) : 20 * Junction.bill L x + refund L r x = fee L r x + paid L r x := by
    unfold fee refund;omega
  have a := congrArg (census 1 1) (funext u)
  have b := congrArg (census 1 1) (funext v)
  rw [census_add,census_add,census_mul,census_mul] at a
  rw [census_add,census_add,census_mul,balance] at b
  have := Purse.reserve h w
  unfold base;omega

theorem weighted (L : List (Box d)) (r : Menu d) (Q : Window d → Prop) :
    fund Q (fee L r) + fund Q (discount L r) ≤
      420*fund Q (fun _ => 1) + 60*fund Q (peak L) := by
  unfold fund;rw [←census_add,←census_mul,←census_mul,←census_add]
  apply census_mono;intro x
  have := max_bill L x
  by_cases q : Q x
  · simp only [q,ite_true,fee,discount,peak];split <;> omega
  simp [q]

theorem available (L : List (Box d)) (r : Menu d) (P : Window d → Prop) :
    fund P (bank L r) = 420*fund P (residue L) + fund P (idle L r) := by
  unfold fund;rw [←census_mul,←census_add]
  apply congrArg (census 1 1);funext y
  by_cases q : P y <;> simp [q,bank]

theorem threshold (L : List (Box d)) (r : Menu d) (P Q : Window d → Prop)
    (a : 420*fund Q (fun _ => 1) + 60*fund Q (peak L) ≤
      420*fund P (residue L) + fund P (idle L r) + fund Q (discount L r)) :
    fund Q (fee L r) ≤ fund P (bank L r) := by
  rw [available];have := weighted L r Q;omega

theorem by_count (L : List (Box d)) (r : Menu d) (P Q : Window d → Prop)
    (a : 8*fund Q (fun _ => 1) ≤ 7*fund P (residue L)) :
    fund Q (fee L r) ≤ fund P (bank L r) := by
  have t : fund Q (peak L) ≤ fund Q (fun _ => 1) := by
    apply census_mono;intro x
    by_cases q : Q x
    · simp only [q,ite_true,peak];split <;> omega
    simp [q]
  apply threshold;omega

end Ternary.Vault
