import Ternary.CylinderGap
import Ternary.CylinderPairs
import Ternary.Cushion

namespace Ternary.Active.Refine.Foot.Offset.Free.Cylinder
open Lower Chart SupportCode Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {b c : Box d}

theorem bounded (r : Nat) (x : Window (5+r)) : deg (tower r) x ≤ 5 := by
  induction r with
  | zero =>
    apply Nat.le_trans _ (Nat.le_of_eq (Orbit.ones 5))
    apply sumI_mono; intro i
    unfold bit; split <;> decide
  | succ n ih =>
    obtain ⟨u,x⟩ := x
    rw [tower,degree (cover n)]
    exact ih x

theorem paid (r : Nat) : Cross.bill (tower r) < Cushion.Htotal (tower r) := by
  have q := Cushion.mass (bounded r)
  have c := Cushion.bill_cap (cover r) (bounded r)
  rw [boxes,Nat.pow_add,Nat.pow_add 4] at q
  rw [Nat.pow_add 4] at c
  rw [show (2^5*2^r)*(269*2^r) = 2^5 * 269 * (2^r * 2^r) by ac_rfl,←Nat.mul_pow,
    show 2*2=4 by decide] at q
  have : 0 < 4^r := Nat.pow_pos (by decide)
  omega

theorem contrast (k : Nat) :
    let d := 5+(26+2*k)
    ∃ L : List (Box d), Double L ∧ Five L ∧ 2^d < L.length ∧
      2^k * chest L < Cross.bill L ∧ Cross.bill L < Cushion.Htotal L ∧
      ∃ C : List (Dual.Pair d), C.Nodup ∧ (∀ b c, (b,c) ∈ C → (c,b) ∉ C) ∧
        2^(26+2*k) ≤ C.length ∧ ∀ p ∈ C, Cross.Residual L p ∧ Fan L p :=
  ⟨tower _,cover _,five _,ample _,failure k,paid _,many _⟩

end Ternary.Active.Refine.Foot.Offset.Free.Cylinder
