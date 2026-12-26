import Ternary.FulmarTrace

/-! Use the sharp all-pair bound to save one full unit on every active block. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

theorem block_each (p : Pure L) (h : Twice L) (c : Window j) :
    price (stars c)*CometCore.load L c ≤
      56*CometCore.load L c + 8*total L (fun b => vol c b%2) := by
  by_cases e : stars c=0
  · have ht := mass_inner h c
    rw [point_marked p e] at ht
    rw [e,price0]
    unfold CometCore.load
    omega
  by_cases f : stars c=1
  · rw [f,price1]; omega
  rw [off_lines p h (by omega)]
  simp

theorem block_bound (p : Pure L) (h : Twice L) (ne : 0<L.length) :
    weighted 0 (CometCore.load L) + 72*2^j ≤ 72*2^j*L.length := by
  have hx := census_mono 1 1
    (f:=fun c => price (stars c)*CometCore.load L c)
    (g:=fun c => 56*CometCore.load L c+8*total L (fun b => vol c b%2))
    (block_each p h)
  rw [census_add,census_mul,census_mul,census_total 1 1 L (fun c b => vol c b%2)] at hx
  simp only [unit_marks,total_const] at hx
  have ht := Tilia.upper p h ne
  rw [Nat.mul_comm L.length] at ht
  unfold CometCore.bill at ht
  unfold weighted
  simp only [Nat.zero_add, Nat.mul_assoc]
  omega

end Ternary.Fulmar
