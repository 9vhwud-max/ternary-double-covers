import Ternary.JayShadow

/-! Nonpoint tests with a shared purchase list. -/
namespace Ternary.Jay
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem sponsored {D : List (Box (d+1))} (s : Sponsors L (Solo L) i D)
    (p : FlareCut.Balanced L) (h : Fills L U) :
    CheckAt (singles L i) (singles U i ++ D.map (fun b => shrink b i)) 1 := by
  intro x hx
  let C := D.map (fun b => shrink b i)
  have ap : Active.count (singles U i++C) x =
      Active.count (singles U i) x + Active.count C x := by simp [Active.count,total]
  change Paid _ (singles U i++C) _
  by_cases a : Paid (singles L i) (singles U i) x
  · unfold Paid at *
    omega
  rcases hx with z|⟨j,e⟩
  · contradiction
  have t := (loss p i x (h _) a).2 j e
  obtain ⟨v,hv⟩ := s _ (joint_solo t) t
  obtain ⟨b,hb,m⟩ := slip_witness p i x (h _) a j e v
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
  obtain ⟨f,g⟩ := List.mem_filter.mp hu
  have us : ∃ w, axis u (old i j)=.one w := by
    rw [←old_box];exact mark_one m e
  obtain ⟨c,hc,hr⟩ := hv _ f (of_decide_eq_true g).1 us
  rw [copy_mark e us hr] at m
  have := pay_mem (A:=C) (List.mem_map.mpr ⟨c,hc,rfl⟩) m
  unfold Paid
  omega

def Resistant (L : List (Box (d+1))) (i : Fin (d+1)) :=
  ∀ D, Sponsors L (Solo L) i D →
    (singlesAt L i≤8 → 3≤D.length) ∧
    (Pairs (singles L i) → 4≤D.length)

structure Core (L : List (Box (d+1))) : Prop where
  balance : FlareCut.Balanced L
  large : ¬Small L
  net : ∃ R, Network L R
  each : ∀ i, Solo L i → Rich L i ∧ Resistant L i

def Projected (A : List (Box d)) :=
  ∃ n, ∃ L : List (Box (n+1)), ∃ f r, Frame A L f r ∧ Core L

end Ternary.Jay
