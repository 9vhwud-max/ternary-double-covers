import Ternary.GrebeClip

/-! Cancel the common rank before reversing a marked square. -/
namespace Ternary.Grebe
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Cube Pine
variable {d : Nat} {L : List (Box d)} {b : Box d} {c : Window d}
open Drake (tilt quota collect spend factor)
theorem pay (P Q : Nat) (h : Double L) (hb : b ∈ L) :
    walk P Q b (claim L b) ≤
      walk P Q b (limit L b) + 117*768*walk P Q b (allSquares b L) := by
  by_cases hz : pairs b = 0
  · apply Nat.le_trans _ (Nat.le_add_right _ _)
    apply walk_mono
    intro c hc
    have hm : b ∈ units L c := List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩
    have h1 := pair_allowance L c b hm
    have hn : net L b c = 0 := by
      have hh := (bills h c b hm).2
      rw [show excluded L c b=0 by omega] at hh
      omega
    have hg := count_sum L c
    have hw : wide L c=0 := by omega
    have hq : goodN L c=0 := by omega
    have ha : count L c=0 := by omega
    have ht := unclipped 0 c
    simp only [main] at ht
    simp [claim,limit,tax,Drake.collect,quota,spend,hw,hq,ha,hn,hz]
    grind
  have hp := walk_mono P Q b (fun c hc => price h
    (List.mem_filter.mpr ⟨hb,decide_eq_true hc⟩ : b ∈ units L c))
  have he := energy b L P Q hb
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  simp only [walk_add,walk_mul] at hp he
  grind

end Ternary.Grebe
