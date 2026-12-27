import Ternary.MotmotGap

/-! Only failed tests, counted in one common projection. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


/-- Only exits witnessing an actual unpaid nonpoint window are charged. -/
def Exit (L U : List (Box (d+1))) (i y : Fin (d+1)) :=
  ∃ j x, old i j=y ∧ axis x j=none ∧ ¬Paid (singles L i) (singles U i) x

theorem Minimal.signal (g : Minimal L U) {y} (h : Exit L U i y) : Sends L i y := by
  obtain ⟨j,x,rfl,e,r⟩ := h
  exact active_loss (g.filling _) r e

theorem Minimal.target (g : Minimal L U) {y} (h : Exit L U i y) : Solo L y :=
  joint_solo (Lyrebird.arrow g.even (g.signal h))

theorem Minimal.cost (g : Minimal L U) (m : Solo L i) {B : List (Box d)}
    (paid : CheckAt (singles L i) (singles U i++B) 1)
    (s : singlesAt L i≤8) : deficit L U i≤B.length := by
  have c : (singles L i).length≤8 := by rw [LimeProfile.singles];exact s
  have t := (levels d).basic _ _ (LimeFree.evenSingles g.even i)
    (small_free c) 1 (by decide) paid
  unfold Enough at t
  rw [List.length_append,show live (singles L i)=1 by simp [live,single_live m]] at t
  unfold deficit gap
  omega

theorem Minimal.isolated (g : Minimal L U) (m : Solo L i) {B : List (Box d)}
    (paid : CheckAt (singles L i) (singles U i++B) 1)
    (q : Separate L (Solo L) i) : deficit L U i+1≤B.length := by
  have t := firm (LimeFree.evenSingles g.even i) (pure_of_separate q) paid (single_live m)
  rw [List.length_append] at t
  have l := g.ledger i
  unfold deficit gap at *
  omega

end Ternary.Motmot
