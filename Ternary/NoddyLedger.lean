import Ternary.NoddyGain

/-! Balance occupancy, bonus and projected loss in one cut. -/
namespace Ternary.Noddy
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot Mynah
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem chips (p : FlareCut.Balanced L) (q : Apart L) (s : Solo L i)
    (h : sumI (rateNet L i)≤10+2*stake (singlesAt L i)) :
    2*chip L + sumI (rateNet L i) ≤ letters L i+2*stake (singlesAt L i)+1 := by
  have g : chip L≤9 := by
    have t : ¬Pairs L := fun a => a i s
    unfold chip;rw [ite_eq_right t];repeat' first | omega | split
  by_cases z : Tri L i
  · by_cases y : ∃ a b, Sends L i a ∧ Sends L i b ∧ a≠b
    · obtain ⟨a,b,u,v,e⟩ := y
      have := full_gain p q u v e
      omega
    have r := lone (A:=L) i (fun a b ha hb => Classical.byContradiction
      fun e => y ⟨a,b,ha,hb,e⟩)
    have w := reach_tri z
    change 3+_≤_+present L i at w
    have := plus_one q s
    omega
  have := no_signal p z
  by_cases r : OpenAt L i
  · have := twice r
    have := plus_one q s
    omega
  obtain ⟨u,v⟩ := shut q s r
  omega

theorem joint_ledger (p : FlareCut.Balanced L) (a : Safe L) (q : Apart L)
    (s : Solo L i) (h : sumI (rateNet L i)≤10+2*stake (singlesAt L i)) :
    2*chip L + sum3 (fun v => fund (restrictList L i v)) + 8*sumI (raw L i) ≤
      letters L i+2*fund L+1 := by
  have := chips p q s h
  have := change_price a i
  omega

end Ternary.Noddy
