import Ternary.PratincoleEscape

/-! Count a controlled shortfall for a whole list of template permissions. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

/-- A label is free or a literal singleton. Fixed pairs will be enlarged. -/
def Plain : {d : Nat} → Sheet d → Prop
  | 0, _ => True
  | _+1, e => (e.1=none ∨ ∃ a, e.1=some (.one a)) ∧ Plain e.2

def Simple (C : List (Sheet j)) := ∀ e∈C, Plain e

def Tags (C : List (Sheet j)) (A : List (List (Box j))) :=
  ∀ B∈A, B≠[] → ∃ e∈C, ∀ b∈B, Matches e b

def Limit (C W : List (Sheet j)) (k : Nat) :=
  ∀ ⦃A : List (List (Box j))⦄ ⦃M : List (Box j)⦄ ⦃Q : List (Sheet j)⦄,
    Solid A → Tags C A → Q ⊆ W → Filled A M Q →
      2^j+groups A ≤ Greylag.size A M+Q.length+k

theorem use_limit {C' W' : List (Sheet j)} {n : Nat}
    (h : Limit C' W' k) (hc : C ⊆ C') (hw : W ⊆ W') (hk : k ≤ n) :
    Limit C W n := by
  intro A M Q hs ht hq hf
  have hp : Tags C' A := by
    intro B hb g
    obtain ⟨e,he,hm⟩ := ht B hb g
    exact ⟨e,hc he,hm⟩
  exact Nat.le_trans (h hs hp (fun _ u => hw (hq u)) hf) (Nat.add_le_add_left hk _)

theorem enlarge {n : Nat} (h : Limit C W k) (q : k≤n) : Limit C W n :=
  use_limit h (fun _ h => h) (fun _ h => h) q

theorem floor_case (C W : List (Sheet 0)) (k : Nat) : Limit C W k := by
  intro A M Q hs _ _ hf
  have := endpoint hs hf
  rw [Nat.pow_zero]
  omega

theorem move_limit {r : Motion j} (hc : Carries r)
    (h : Limit (C.map r.tag) (W.map r.tag) k) : Limit C W k := by
  intro A M Q hs ht hq hf
  have he : Solid (moved r A) := by
    intro B hb
    obtain ⟨L,hl,rfl⟩ := List.mem_map.mp hb
    exact even_move r (hs _ hl)
  have hp : Tags (C.map r.tag) (moved r A) := by
    intro B hb z
    obtain ⟨L,hl,rfl⟩ := List.mem_map.mp hb
    obtain ⟨e,t,m⟩ := ht L hl (by rintro rfl;exact z rfl)
    exact ⟨_,List.mem_map.mpr ⟨_,t,rfl⟩,tail_form r m⟩
  have hu : Q.map r.tag ⊆ W.map r.tag := by
    intro f hm
    obtain ⟨e,t,rfl⟩ := List.mem_map.mp hm
    exact List.mem_map.mpr ⟨_,hq t,rfl⟩
  have := h he hp hu (carry_fill hc hf)
  rwa [carry_groups,carry_cost,List.length_map] at this

end Ternary.Roller
