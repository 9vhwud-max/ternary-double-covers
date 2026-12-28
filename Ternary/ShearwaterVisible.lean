import Ternary.ShearwaterLedger

/-! Every singleton column at saturation must be constant. -/
namespace Ternary.Shearwater
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem visible (ih : Bound d) (h : Heavy L) (s : 10≤L.length)
    (i : Fin (d+1)) (x : total L (HaloAxis.flag i)≠0) :
    total L (HaloAxis.flag i)=L.length ∧ ∃ v, (restrictList L i v).length=L.length := by
  have p := partial_even h.1
  have e := NovaCover.lengths L i
  rw [LimeProfile.singles] at e
  have z := Mint.noUnit (LimeFree.evenSingles p i)
  rw [LimeProfile.singles] at z
  have l := not_two h i
  have w := h.2.1
  obtain ⟨y,u,m⟩ := limits (LimeProfile.balance L i) (classLength L i) e
    (coloured h i) (fun v => Mint.noUnit (LimeProfile.fixed p i v))
  have q := h.2.2
  rw [Nat.pow_succ] at q
  refine ledger (S:=NovaCover.weight (singles L i)) (Nat.two_pow_pos d) ⟨s,w⟩ (by omega) u e m (LimeHue.splitWeight L i)
    ?_ ?_ ?_ q
  · refine Nat.le_trans ?_ (NovaCover.charge p i y)
    exact census_mono 1 1 (fun t => (NovaCover.range L (KiteFace.star i t)).1)
  · have a := Nova.rate d (LimeFree.evenSingles p i)
      (by rw [LimeProfile.singles];omega)
    rw [LimeProfile.singles] at a
    exact a
  exact fun v => layer ih (fixed_twice h.1 i v) (Nat.le_trans (m v).1 w)

theorem visible_one (ih : Bound d) (h : Heavy L) (s : 10≤L.length)
    (i : Fin (d+1)) (x : total L (HaloAxis.flag i)≠0) :
    ∃ v, ∀ b∈L, axis b i=.one v := by
  obtain ⟨a,v,c⟩ := visible ih h s i x
  have q := LimeProfile.balance L i v
  have m := countCap L i
  have y : amount L i v = L.length := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> unfold sum3 at m <;> omega
  unfold amount bucket at y
  rw [List.length_map] at y
  have u := List.length_filter_eq_length_iff.mp y
  exact ⟨v,fun b n => of_decide_eq_true (u b n)⟩

end Ternary.Shearwater
