import Ternary.GrayhoodThreshold

/-! Keep a common price when crossing to an opening. -/
namespace Ternary.Tangara
open Lower Chart
set_option maxHeartbeats 5820000
set_option maxRecDepth 5826

variable {d : Nat} {L : List (Box d)} {b e : Box d} {c : Window d} {I J : List (Fin d)}
open Plover Heron Pine Auk Brant
variable {i j k l : Fin d} {v z : Window d}
open scoped Classical
open Whiteneck
open Violetcap
open Specklewing
variable {f : Weight d} {R : Nat}
open Whiskerwing
open Topaza
open Cloudfinch
open Bluecap
open Tigerfinch
open Grayhood

/-- Clip at a budget that is unchanged by the move to a pin. -/
noncomputable def clipped (L : List (Box d)) (r : Nat) (i j k : Fin d) (z : Window d) :=
  min (coin L (tariff L r) i j k z) (linePrice L r k z)

theorem clip_hit {r : Nat} (h : 0 < clipped L r i j k z) :
    Signal L z i j k ∧ countAt L z=2 :=
  pin_of_payment (Nat.lt_of_lt_of_le h (Nat.min_le_left ..))

theorem move (hd : 1≤d) (r : Nat) (hs : Signal L z i j k) (p : Hop k v z)
    (hi : tick L v i=1) (hj : tick L v j=1) (hk : tick L v k=1) :
    linePrice L r k v ≤ alt k (clipped L r i j k) v := by
  have a : tariff L r v ≤ purse L (tariff L r) i k z := by
    simpa only [purse,hi,Nat.mul_one] using p.symm.pays (fun x => tariff L r x * tick L x i)
  have b : tariff L r v ≤ purse L (tariff L r) j k z := by
    simpa only [purse,hj,Nat.mul_one] using p.symm.pays (fun x => tariff L r x * tick L x j)
  have e : linePrice L r k z = linePrice L r k v := by
    obtain ⟨_,_,_,_,rfl⟩ := p
    exact line_fixed ..
  apply Nat.le_trans _ (p.pays (clipped L r i j k))
  rw [clipped,e,Whiskerwing.coin,ite_eq_left hs]
  have := per_line hd L r k v
  have := at_receipt hd hk r
  omega

theorem clip_charge (h : Double L) (hd : 1≤d) (r : Nat) (i j k : Fin d) (v : Window d) :
    linePrice L r k v * Brant.good L i j k v ≤
      linePrice L r k v * rain L i j k v +
      d*(bill L [j,k] i v + bill L [i,k] j v + bill L [i,j] k v) +
      alt k (clipped L r i j k) v + alt k (clipped L r j i k) v := by
  unfold Brant.good
  by_cases u : Match L v i j k
  · rw [yes u,Nat.mul_one]
    by_cases w : rain L i j k v = 0
    · by_cases s : bill L [j,k] i v + bill L [i,k] j v + bill L [i,j] k v=0
      · obtain ⟨z,p,e|e⟩ := forward h u (intact h u (by omega))
        · have := move hd r e p u.hi u.hj u.hk; omega
        have := move hd r e p u.hj u.hi u.hk; omega
      have t := Nat.mul_le_mul_left d (Nat.one_le_iff_ne_zero.mpr s)
      rw [Nat.mul_one] at t
      have := per_line hd L r k v; omega
    have t := Nat.mul_le_mul_left (linePrice L r k v) (Nat.one_le_iff_ne_zero.mpr w)
    rw [Nat.mul_one] at t
    omega
  rw [no u,Nat.mul_zero]
  exact Nat.zero_le _

end Ternary.Tangara
