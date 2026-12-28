import Ternary.PomarineOrder

/-! The sharp one-unit rate with four unassigned templates. -/
namespace Ternary.Pomarine
open Lower Chart
set_option maxHeartbeats 2690000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Coot Sungrebe Sparrowhawk Robinchat
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}
  {A : List (List (Box d))} {V : List (List (Box (d+1)))}
  {R T : List (Sheet d)} {Q S : List (Sheet (d+1))}
variable {x y : Nat} {e f : Sheet d}
variable {b c : Box d}
open scoped Classical

theorem sharp_first (h : DawnMix.Mixed L M) (hd : Uses L T) (ht : T.length≤4)
    (hn : L.length+M.length≤2^d+1) :
    L.length≤Hillstar.rate d ∧ (2≤d → 2*d≤L.length → Pure L ∧ L.length=2*d) := by
  obtain ⟨e,he⟩ := (gap h hd hn).resolve_right (by omega)
  obtain ⟨r,hr⟩ := rank_one e
  have hc : Bulbul.Clean (L.map r.box) := by
    apply Bulbul.stair_ok
    intro b hb
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact (hr c (he c hc)).1
  have hm := mixed_move r h
  have hk : (L.map r.box).length+(M.map r.box).length≤2^d+1 := by simpa using hn
  refine ⟨by simpa using (Tattler.first hm hc hk).1,?_⟩
  intro hl hs
  obtain ⟨hp,hq⟩ := Tattler.reached hm hc hk hl (by simpa using hs)
  exact ⟨fun b hb => (hr b (he b hb)).2.mp (hp _ (List.mem_map.mpr ⟨b,hb,rfl⟩)),
    by simpa using hq⟩

end Ternary.Pomarine
