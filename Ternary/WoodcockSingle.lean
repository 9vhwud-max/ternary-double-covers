import Ternary.WoodcockMatrix

/-! All singleton columns are allowed to split between the letters. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


def Priced (d : Nat) :=
  ∀ A : List (Box d), Twice A → A.length≤13 → 16*CometCore.weight A≤2^d*peak A.length

theorem children (ih : Priced d) (p : Twice L) (s : L.length≤13)
    (i : Fin (d+1)) (v : Fin 3) :
    16*CometCore.weight (restrictList L i v)≤2^d*peak (restrictList L i v).length := by
  exact ih _ (Shearwater.fixed_twice p i v) (Nat.le_trans
    (show (restrictList L i v).length≤L.length by
      unfold restrictList;rw [List.length_map];apply List.length_filter_le) s)

theorem all_single (ih : Priced d) (p : Twice L) (s : L.length≤13)
    (i : Fin (d+1)) (l : total L (HaloAxis.flag i)=L.length) :
    16*CometCore.weight L≤2^(d+1)*peak L.length := by
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles,l] at e
  have g : sum3 (fun v => (restrictList L i v).length)=L.length := by omega
  have m (v) := Mint.noUnit (LimeProfile.fixed (Shearwater.partial_even p) i v)
  have h := join_prices s (m 0) (m 1) (m 2) g
  have t := Nat.mul_le_mul_left (2^d) h
  simp only [Nat.mul_add] at t
  have k := children ih p s i
  have a := LimeCore.twiceStar p i
  have u := LimeHue.splitWeight L i
  simp only [KiteFace.star,sum3] at a u
  rw [Nat.pow_succ,Nat.mul_right_comm]
  have := k 0;have := k 1;have := k 2;omega

end Ternary.Woodcock
