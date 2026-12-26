import Ternary.FulmarBin

/-! A point tail separates whole head occurrences. -/
namespace Ternary.Fulmar
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore
variable {j d : Nat} {L : List (Box j)} {c : Window j}

open scoped Classical

variable {B : List (Box (d+j))}

theorem tally_cons (b : Box j) (B : List (Box j)) (x : Point j) :
    tally (b::B) x = hit b x+tally B x := by simp [tally]

theorem bin_tally (t : Point d) (B : List (Box (d+j))) (x : Point j) :
    tally (bin j t B) x = tally B (merge x t) := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    rw [tally_cons,hit_merge]
    unfold bin at *
    rcases hitBit (separate d j b).2 t with e|e <;>
      simp [tally_cons,e,ih]

theorem point_hit (hu : Uniform j d B) {b : Box (d+j)} (hb : b∈B)
    {t : Point d} (ht : hit (separate d j b).2 t=1) (y : Point d) :
    hit (separate d j b).2 y = if y=t then 1 else 0 := by
  obtain ⟨u,h⟩ := (hu b hb).2
  have e : t=u := by
    rw [h] at ht
    split at ht
    · assumption
    · contradiction
  subst u
  exact h y

theorem away_tally (hu : Uniform j d B) (t : Point d) (x : Point j) (y : Point d) :
    tally (away j t B) (merge x y) =
      if y=t then 0 else tally B (merge x y) := by
  induction B with
  | nil => simp [away,tally]
  | cons b B ih =>
    have ht := ih (fun u hv => hu u (by simp [hv]))
    unfold away at *
    rcases hitBit (separate d j b).2 t with e|e
    · by_cases f : y=t
      · subst y
        simp [tally_cons,e,ht,hit_merge]
      · simp [tally_cons,e,ht,f]
    · have ep := point_hit hu (show b∈b::B from List.mem_cons_self) e y
      by_cases f : y=t
      · subst y; simp [e,ht]
      simp [e,ht,f,tally_cons,hit_merge,ep]

end Ternary.Fulmar
