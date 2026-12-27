import Ternary.NoddyLedger

/-! Repair just the nonpoint tests on the free child. -/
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


theorem restore (p : FlareCut.Balanced L) (h : CheckAt L U 1)
    {T : List (Fin (d+1))} (e : ∀ y, Sends L i y → y∈T)
    {B : List (Box d)} (s : Motmot.Budget L i T B) :
    CheckAt (singles L i) (singles U i++B) 1 := by
  intro x hx
  have ap : Active.count (singles U i++B) x =
      Active.count (singles U i) x+Active.count B x := by simp [Active.count,total]
  by_cases a : Paid (singles L i) (singles U i) x
  · unfold Paid at *
    omega
  rcases hx with z|⟨j,w⟩
  · contradiction
  obtain ⟨v,f⟩ := s _ (e _ (active_loss (each h i x) a w))
  obtain ⟨c,hc,t⟩ := slip_witness p i x (each h i x) a j w v
  have := pay_mem (f hc) t
  unfold Paid
  omega

theorem star_cost (p : FlareCut.Balanced L) (q : Apart L) (s : Solo L i)
    (h : CheckAt L U 1) :
    2^d+1≤(singles L i).length+(singles U i).length+sumI (raw L i) := by
  let T := (List.finRange (d+1)).filter (fun y => decide (Sends L i y))
  obtain ⟨B,e,b⟩ := Motmot.buy L i T
  have u (y) (hy : Sends L i y) : y∈T := by simp [T,hy]
  have g := Jay.firm (LimeFree.evenSingles p i) (pure_of_separate (q _))
    (restore p h u b) (single_live s)
  rw [List.length_append,e] at g
  unfold raw
  rw [as_list,Motmot.weighted,Nat.add_assoc]
  exact g

end Ternary.Noddy
