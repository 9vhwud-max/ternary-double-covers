import Ternary.NettleBill

/-! New modular floors and consequences for exact covers with limited activity. -/
namespace Ternary.Nettle
open Lower Chart Joint Support Xylem Wren Mallow
open Active (Modular)
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

theorem five_cost {L : List (Box 5)} (h : Modular L) :
    146790 ≤ 3065*C L 0 + 3490*C L 1 + 3680*C L 2 + 3660*C L 3 +
      3680*C L 4 + 3680*C L 5 := by
  have hs := Mallow.lift tariff 9786 bill h
  rw [sum5 L (fun k => (5-k)*tariff k+2*k*tariff (k-1))] at hs
  exact hs

theorem five {L : List (Box 5)} (h : Modular L) : 41 ≤ L.length := by
  have t (f : List Nat) : allWeight 5 (fun k => 50400*coeff f k) 0 ≤
      total L (fun b => Active.Modular.budget 5 (coeff f) (pairs b)) :=
    Active.Modular.layer (coeff f) h
  simp only [sum5 L (Active.Modular.budget 5 _)] at t
  have hh : 50400 ≤ 25200*C L 0 + 16800*C L 1 + 0*C L 2 + 0*C L 3 +
      0*C L 4 + 0*C L 5 := t [0,0,0,0,0,1]
  have := five_cost h
  have := size5 L
  omega

theorem six {L : List (Box 6)} (h : Modular L) : 75 ≤ L.length :=
  Active.Modular.step_bound (b := 41) (fun _ => five)
    [0,0,40,72,176,355] 38707200 464486400 (by decide +kernel) (by decide +kernel) h

theorem seven_mod {L : List (Box 7)} (h : Modular L) : 138 ≤ L.length :=
  Active.Modular.step_bound (b := 75) (fun _ => six)
    [0,0,126,243,432,1110,1591] 290304000 4064256000
    (by decide +kernel) (by decide +kernel) h

theorem eight {L : List (Box 8)} (h : Modular L) : 255 ≤ L.length :=
  Active.Modular.step_bound (b := 138) (fun _ => seven_mod)
    [0,0,900,1770,3265,4975,16275,10178] 4838400000 77414400000
    (by decide +kernel) (by decide +kernel) h

open Active

theorem nine_repair {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    527 ≤ L.length + R.length := by
  have := repair_bound (fun _ => Larch.lower8) (fun _ => eight) h hr
  omega

theorem repair_necessary {L : List (Box 9)} (h : Double L) (v : L.length < 512)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    16 ≤ R.length ∧ (L.length = 496 → 31 ≤ R.length) := by
  have := nine_repair h hr
  omega

theorem at_most_eight {d : Nat} {L : List (Box d)} (h : Double L)
    (mask : Word Bool d) (size : marked mask ≤ 8)
    (hd : 8 ≤ d) (off : ∀ i, axis mask i = false → inactive L i) :
    cascade 255 266 (d-8) ≤ L.length := by
  apply mixed_mask (fun _ => eight) (fun _ => Larch.lower8) h mask size hd
  intro c hc
  apply clean_count h
  intro i
  cases e : axis mask i with
  | false => exact .inl (off i e)
  | true => exact .inr (hc i e)

theorem sixteen_axes {L : List (Box 16)} (h : Double L) (mask : Word Bool 16)
    (size : marked mask ≤ 8) (off : ∀ i, axis mask i = false → inactive L i) :
    65582 ≤ L.length :=
  at_most_eight h mask size (by decide) off

theorem eight_strict {d : Nat} {L : List (Box d)} (h : Double L) (mask : Word Bool d)
    (size : marked mask ≤ 8) (lo : 8 ≤ d) (hi : d ≤ 16)
    (off : ∀ i, axis mask i = false → inactive L i) : 2^d < L.length := by
  apply Nat.lt_of_lt_of_le _ (at_most_eight h mask size lo off)
  have c : ∀ n : Fin 17, 8 ≤ n.val → 2^n.val < cascade 255 266 (n.val-8) := by
    decide +kernel
  exact c ⟨d,by omega⟩ lo

end Ternary.Nettle
