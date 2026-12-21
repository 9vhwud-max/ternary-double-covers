import Ternary.RiseReserve

/-! Apply the strict reserve to the global account, before paying the residual bill. -/
namespace Ternary.Active.Refine.Foot.Offset.Free.Rise
open Lower Chart SupportCode Joint Boost Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {D : List (Dual.Pair d)} {x : Window d}


def bump (d : Nat) := if d = 9 then 404 else addOn d

theorem floor (cov : Double L) (hd : 9 ≤ d) :
    18*2^d + bump d ≤ 2^d * total L rate + Boost.gain L := by
  unfold bump; split
  · next e => subst d; exact nine cov
  have := saved cov hd; omega

theorem credit (cov : Double L) (hd : 9 ≤ d) (idx : Index L D) :
    18*2^d + bump d ≤ Free.credit L D :=
  Nat.le_trans (floor cov hd) (stronger cov idx)

theorem mass (cov : Double L) (hd : 9 ≤ d) :
    24*4^d + 72*2^d + 4*bump d ≤ 24*(2^d*L.length) + Cross.bill L := by
  have := floor cov hd; have := Cross.income cov; omega

theorem pay (cov : Double L) (idx : Index L D) (hd : 9 ≤ d)
    (small : Cross.bill L ≤ 72*2^d + 4*bump d) :
    2 * total D (Free.volume L) ≤ Free.credit L D ∧ 2^d ≤ L.length := by
  have := mass cov hd
  have := conservation cov idx
  exact ⟨by omega,(compensated cov idx (by omega)).1⟩

theorem debt (cov : Double L) (bad : L.length < 2^d) :
    2^d * (24 * (2^d - L.length) + 72) + 4*bump d ≤ Cross.bill L := by
  have q := mass cov (Dual.dimension cov bad)
  have t : 24 * 4^d = 2^d * (24 * (2^d - L.length)) + 24 * (2^d * L.length) := by
    rw [Nat.mul_left_comm (2^d) 24,←Nat.mul_add,←Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt bad),
      ←Nat.mul_pow,show 2*2=4 by decide]
  rw [t] at q
  rw [Nat.mul_add]; omega

def step (d : Nat) := if d = 9 then 13 else if d = 10 then 8 else
  if d = 11 then 5 else if d = 12 then 3 else if d = 13 then 2 else 1

private theorem round (hd : 9 ≤ d) : 2^d * (step d - 1) < 16*bump d := by
  by_cases e : d ≤ 13
  · rcases (show d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 by omega)
      with rfl|rfl|rfl|rfl|rfl <;> decide
  have z : step d = 1 := by unfold step; repeat' first | omega | split
  rw [z,Nat.sub_self,Nat.mul_zero]
  unfold bump addOn; split <;> omega

theorem amount (cov : Double L) (idx : Cross.Lists L D) (bad : L.length < 2^d) :
    96 * (2^d - L.length) + 288 + step d ≤ D.length + total D (slot L) ∧
    48 * (2^d - L.length) + 144 + (step d + 1)/2 ≤ D.length := by
  have a := debt cov bad
  have t := Cross.budget cov idx
  have p := Cross.cap L D
  have v := round (Dual.dimension cov bad)
  have q : 2^d*(96*(2^d-L.length)+288+(step d - 1)) < 2^d*(D.length + total D (slot L)) := by
    rw [Nat.mul_add,show 96*(2^d-L.length)+288 = 4*(24*(2^d-L.length)+72) by omega,
      Nat.mul_left_comm (2^d) 4]
    omega
  have := Nat.lt_of_mul_lt_mul_left q
  have l : total D (slot L) ≤ total D (fun _ => 1) := by
    apply total_le; intro p _; unfold slot; split <;> omega
  rw [total_const] at l; omega

theorem needed (cov : Double L) (bad : L.length < 2^d) :
    ∃ D, Cross.Exact L D ∧
       96 * (2^d - L.length) + 288 + step d ≤ D.length + total D (slot L) ∧
       48 * (2^d - L.length) + 144 + (step d + 1)/2 ≤ D.length := by
  obtain ⟨D,g⟩ := Cross.extract L
  exact ⟨D,g,amount cov (fun p m => (g.2.1 p).mpr m) bad⟩

theorem nine_pairs {L : List (Box 9)} (cov : Double L) (bad : L.length < 512) :
    ∃ D, Cross.Exact L D ∧ 199 ≤ D.length ∧ (total D (slot L) = 0 → 397 ≤ D.length) := by
  obtain ⟨D,h,v,w⟩ := needed cov bad
  rw [show step 9=13 by rfl] at v w
  exact ⟨D,h,by omega,by omega⟩

end Ternary.Active.Refine.Foot.Offset.Free.Rise
