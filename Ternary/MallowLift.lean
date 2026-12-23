import Ternary.MallowExact
import Ternary.LarchTail

/-! Lift the extra price for four-dimensional sections and retain exactness in the three letter children. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096


def tariff4 (k : Nat) : Nat := if k = 1 then 10 else 9

theorem optimal_ranks {L : List (Box 4)} (h : Modular L) (n : L.length = 21) :
    c40 (table L) = 0 ∧ c41 (table L) = 9 ∧ c42 (table L) = 0 ∧
    c43 (table L) = 6 ∧ c44 (table L) = 6 := by
  rw [table_prof]
  exact Support.optimal _ (Support.valid4 (four_exact h n) n)

theorem quote4 (L : List (Box 4)) (h : Modular L) :
    198 ≤ total L (fun b => tariff4 (pairs b)) := by
  have fl := Active.Modular.four h
  have size := mass_table L
  rw [rank_table L tariff4]
  simp [mass4,tariff4,P0] at size ⊢
  by_cases e : L.length = 21
  · have := (optimal_ranks h e).2.1
    simp only [P0] at this
    omega
  · omega

def f5 := [0,0,9,18,13,155]
def from4 (k : Nat) : Nat := (5-k)*tariff4 k + 2*k*tariff4 (k-1)

theorem five {L : List (Box 5)} (h : Modular L) : 40 ≤ L.length := by
  have hs : 2970 ≤ total L (fun b => from4 (pairs b)) := lift tariff4 198 quote4 h
  have hc : ∀ k : Fin 6,
      Active.Modular.budget 5 (coeff f5) k.val + 403200 * from4 k.val ≤ 36288000 :=
    by decide +kernel
  have hi : 39*36288000 < allWeight 5 (fun t => 50400*coeff f5 t) 0 + 403200*2970 :=
    by decide +kernel
  have hb := total_le L
    (fun b => Active.Modular.budget 5 (coeff f5) (pairs b) + 403200*from4 (pairs b))
    (fun _ => 36288000) (fun b _ => hc ⟨_,Nat.lt_succ_of_le (pairs_le b)⟩)
  rw [total_plus,total_scale,total_const] at hb
  have := Nat.lt_of_lt_of_le hi (Nat.le_trans (Nat.add_le_add
    (Active.Modular.layer (coeff f5) h) (Nat.mul_le_mul_left 403200 hs)) hb)
  omega

theorem six {L : List (Box 6)} (h : Modular L) : 73 ≤ L.length :=
  Active.Modular.step_bound (b := 40) (fun _ => five)
    [0,0,40,72,176,355] 38707200 464486400 (by decide +kernel) (by decide +kernel) h

theorem seven {L : List (Box 7)} (h : Modular L) : 135 ≤ L.length :=
  Active.Modular.step_bound (b := 73) (fun _ => six)
    [0,0,126,243,432,1110,1591] 290304000 4064256000
    (by decide +kernel) (by decide +kernel) h

theorem eight {L : List (Box 8)} (h : Modular L) : 250 ≤ L.length :=
  Active.Modular.step_bound (b := 135) (fun _ => seven)
    [0,0,900,1770,3265,4975,16275,10178] 4838400000 77414400000
    (by decide +kernel) (by decide +kernel) h

open Active

theorem nine_repair {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    524 ≤ L.length + R.length := by
  have := repair_bound (fun _ => Larch.lower8) (fun _ => eight) h hr
  omega

theorem repair_necessary {L : List (Box 9)} (h : Double L) (v : L.length < 512)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    13 ≤ R.length ∧ (L.length = 496 → 28 ≤ R.length) := by
  have := nine_repair h hr
  omega

theorem at_most_eight {d : Nat} {L : List (Box d)} (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    cascade 250 266 (d-8) ≤ L.length := by
  apply mixed_mask (fun _ => eight) (fun _ => Larch.lower8) h mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

theorem ten_axes {L : List (Box 10)} (h : Double L) (mask : Word Bool 10)
    (size : marked mask ≤ 8) (off : ∀ i, axis mask i = false → inactive L i) :
    1036 ≤ L.length :=
  at_most_eight h mask size (by decide) off


theorem eleven_axes {L : List (Box 11)} (h : Double L) (mask : Word Bool 11)
    (size : marked mask ≤ 8) (off : ∀ i, axis mask i = false → inactive L i) :
    2054 ≤ L.length :=
  at_most_eight h mask size (by decide) off

end Ternary.Mallow
