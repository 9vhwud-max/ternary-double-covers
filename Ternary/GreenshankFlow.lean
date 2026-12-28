import Ternary.RockfowlCost

/-! Tracking an arbitrary point through all four cuts. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}

/-- The charge at one point need not be averaged over the cube. -/
def peakAt (L : List (Box d)) (x : Point d) := max (live L) (tally L x / 2)

theorem pure_tail {b : Box (d+1)} (p : AllPair b) :
    AllPair b.2 ∧ ∃ a, b.1=.omitOne a := by
  cases e : b.1 <;> simp [AllPair,e] at p ⊢
  exact p

theorem pure_crop (p : Pure B) (u : Cut) : Pure (crop u B) := by
  intro b hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (Rosefinch.crop_row B u hb)
  exact (pure_tail (p c hc)).1

theorem star_drop (p : Pure B) : crop none B=[] := by
  apply Rosefinch.pair_nil
  intro b hb
  obtain ⟨a,e⟩ := (pure_tail (p _ hb)).2
  rw [e]
  rfl

theorem point_flow (B : List (Box (d+1))) (i : Fin 3) (x : Point d) :
    2*tally B (i,x) ≤ Greylag.four (fun u => tally (crop u B) x) := by
  induction B with
  | nil => exact Nat.le_refl 0
  | cons b B ih =>
    have step (u : Cut) : tally (crop u (b::B)) x =
        shows u b.1 * hit b.2 x + tally (crop u B) x := by
      by_cases e : shows u b.1=1
      · simp only [crop,e,ite_true,tally_cons,Nat.one_mul]
      have z : shows u b.1=0 := by unfold shows at e ⊢;omega
      simp [crop,z]
    have h : b.1.hit i ≤ 1 := by
      have small (s : Side) (v : Fin 3) : s.hit v ≤ 1 := by
        cases s <;> rename_i a <;> revert a v <;> decide
      exact small _ _
    have hx : hit b (i,x) ≤ hit b.2 x := by
      simpa [hit] using Nat.mul_le_mul_right (hit b.2 x) h
    have h2 : Greylag.four (fun u => shows u b.1 * hit b.2 x) = 2*hit b.2 x := by
      rw [←Greylag.faces b.1]
      simp only [Greylag.four,Nat.add_mul]
    have ht : tally (b::B) (i,x)=hit b (i,x)+tally B (i,x) := rfl
    simp only [step,four_add,h2]
    omega

end Ternary.Greenshank
