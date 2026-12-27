import Ternary.MynahHeavy

/-! A total of at most five at indegree four. -/
namespace Ternary.Mynah
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird Motmot
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem cheap_sparse (A : List (Box d)) (j k : Fin d)
    (s : singlesAt A j≤6) (g : ∃ v, 4≤tickets A j k v) : fee A k j≤1 := by
  obtain ⟨v,t⟩ := g
  have w : v=0 ∨ v=1 ∨ v=2 := (by decide : ∀ v : Fin 3, v=0 ∨ v=1 ∨ v=2) v
  have e := tally_tickets A j k
  unfold fee
  rcases w with rfl|rfl|rfl <;> omega

theorem four_price {a b c t : Fin d} (p : FlareCut.Balanced A) (s : singlesAt A j≤6)
    (ga : Sends A a j) (gb : Sends A b j) (gc : Sends A c j) (gt : Sends A t j)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) (at' : a≠t) (bt : b≠t) (ct : c≠t) :
    fee A a j + fee A b j + fee A c j + fee A t j ≤5 := by
  have := fee_bound A a j;have := fee_bound A b j
  have := fee_bound A c j;have := fee_bound A t j
  have u (x y : Fin d) (h : 2≤fee A x j → ∃ v, 4≤tickets A j y v) :
      2≤fee A x j → fee A y j≤1 := fun z => cheap_sparse A _ _ s (h z)
  have := u _ _ (four_skew p s ga gb gc gt ab ac bc at' bt ct)
  have := u _ _ (four_skew p s ga gc gb gt ac ab bc.symm at' ct bt)
  have := u _ _ (four_skew p s ga gt gb gc at' ab bt.symm ac ct.symm bc)
  have := u _ _ (four_skew p s gb gc ga gt bc ab.symm ac.symm bt ct at')
  have := u _ _ (four_skew p s gb gt ga gc bt ab.symm at'.symm bc ct.symm ac)
  have := u _ _ (four_skew p s gc gt ga gb ct ac.symm at'.symm bc.symm bt.symm ab)
  omega

end Ternary.Mynah
