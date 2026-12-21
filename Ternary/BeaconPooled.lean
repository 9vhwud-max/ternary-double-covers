import Ternary.BeaconInventory
import Ternary.BeaconSparseCycles

namespace Ternary.Beacon
open Active Active.Refine Stream Lower Chart SupportCode
open Active.Refine.Foot Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2200000
variable {d : Nat} {L : List (Box d)} {i : Fin d} {r : Nat} {x : Window d}

open Active.Refine.Foot.Offset Active.Refine.Foot.Offset.Front
open Active.Refine.Foot.Offset.Front.Purse
variable {F : Box d → Nat} {G : Box d → Box d → Nat}

def lightRent (L : List (Box d)) (F : Box d → Nat) (G : Box d → Box d → Nat) (x : Window d) :=
  if count L x = 2 then rent L F G x else 0

theorem atFive (h : Double L) (w : Five L) (a : Fees L F G) :
    6*4^d + 8*census 1 1 (dark L) + 6*census 1 1 (residue L) +
      6*census 1 1 (Stream.idle L) ≤ 6*(2^d*L.length) + census 1 1 (lightRent L F G) := by
  let B := fun x => Stream.net L 5 x - 6*residue L x + lightRent L F G x
  have u : Budget L B := by
    intro r x
    by_cases e : 4 ≤ count L x
    · have t := Stream.pop_bound w r x
      have y := Stream.clipped L r x
      by_cases iz : ∀ s, pressure L s x = 0
      · simp [iz r]
      have m : 10 ≤ B x := by
        have v : Stream.idle L x = 0 := ite_eq_right (fun q => iz q.2)
        simp [B,Stream.net,Stream.remainder,Stream.heavy,Stream.allowance,v,e,residue,OuterPay.surplusMark]
        omega
      by_cases q : quota L r x = 3
      · rw [q];omega
      have no : ¬Stream.Star L r x := fun y => q (ite_eq_left y)
      rw [quota,ite_eq_right no] at q ⊢
      rw [show min 3 (pop L r x) = pop L r x by omega]
      have v := Nat.mul_le_mul_left (pop L r x) m
      rw [Nat.mul_comm _ 10] at v;omega
    have pk : Peak L (lightRent L F G) := by
      intro s y c
      have := localRent h a s y
      rw [lightRent,ite_eq_left c];omega
    have z : residue L x = 0 := by unfold residue OuterPay.surplusMark;omega
    simpa only [B,z,Nat.mul_zero,Nat.sub_zero] using
      cover_cost h (by decide : 3 ≤ 5) (by decide) w pk r x
  have p (x : Window d) :
      B x + 8*dark L x + 6*residue L x + 6*Stream.idle L x =
        Stream.allowance L x + lightRent L F G x := by
    have e : count L x % 4 + 2*carry L x = 2 := carry_formula h x
    unfold B Stream.net Stream.remainder Stream.allowance Stream.heavy dark residue OuterPay.surplusMark Stream.idle
    split <;> split <;> omega
  have l := congrArg (census 1 1) (funext p)
  simp only [census_add,census_mul] at l
  have := Stream.allowance_total L
  have := Stream.global h u
  omega

theorem cheap (L : List (Box d)) (F : Box d → Nat) (G : Box d → Box d → Nat) :
    census 1 1 (lightRent L F G) ≤ expense L F G := by
  apply Nat.le_trans _ (invoice L F G)
  apply census_mono; intro x;unfold lightRent;split <;> omega

theorem scarcity (h : Double L) (w : Five L) (a : Fees L F G)
    (small : L.length < 2^d) :
    6*2^d + 8*census 1 1 (dark L) + 6*census 1 1 (residue L) +
      6*census 1 1 (Stream.idle L) ≤ expense L F G := by
  have := cheap L F G
  have := atFive h w a
  have b := Nat.mul_le_mul_left (2^d) (show L.length+1 ≤ 2^d from small)
  rw [Nat.mul_add,Nat.mul_one,←Nat.mul_pow,show 2*2=4 by rfl] at b
  omega

theorem intermediate (h : Double L) (w : Five L) (a : Fees L F G)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (net : 4^d + 20*Prism.chosen g ≤ 20*census 1 1 (Prism.seen g))
    (fee : 5*expense L F G ≤ 2*4^d) : 2^d ≤ L.length := by
  apply Nat.le_of_not_gt
  intro s
  have := scarcity h w a s
  have := Prism.union h ok
  have := Nat.two_pow_pos d
  omega

theorem jointCompensation {n z W : Nat} {R : List (Box (n+1))}
    {f : Box (n+1) → Nat} {e : Box (n+1) → Box (n+1) → Nat}
    (h : Double R) (w : Five R) (a : Fees R f e)
    (A : Fin z → BeaconSparse.Packet n) (s : Aurora.Selector n)
    {g : Fin (n+1) → Window (n+1) → Nat} (ok : ∀ i x, g i x ≤ Prism.source R i x)
    (pos : 0 < W) (fits : ∀ x, BeaconSparse.spent A x ≤ W)
    (pay : W*(57*census 1 1 (lightRent R f e) + 456*Prism.chosen g) ≤
      4*BeaconSparse.collect R g A W s + W*(342*census 1 1 (Stream.idle R))) :
    2^(n+1) ≤ R.length := by
  have p := BeaconSparse.pack A h ok s fits
  have k : 57*census 1 1 (lightRent R f e) + 456*Prism.chosen g ≤
      4*(114*(census 1 1 (dark R) + Prism.chosen g) + 41*census 1 1 (residue R)) +
        342*census 1 1 (Stream.idle R) := by
    apply Nat.le_of_mul_le_mul_left _ pos
    conv => rhs; rw [Nat.mul_add,Nat.mul_left_comm W 4]
    exact Nat.le_trans pay (Nat.add_le_add_right (Nat.mul_le_mul_left 4 p) _)
  have := atFive h w a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (n+1))
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

end Ternary.Beacon
