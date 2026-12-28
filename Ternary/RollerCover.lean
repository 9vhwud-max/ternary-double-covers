import Ternary.RollerFive

/-! Four arbitrary templates retain every credit; five retain all but three. -/
namespace Ternary.Roller
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag Flycatcher Goldcrest Oilbird
open scoped Classical
variable {j : Nat} {L : List (Box j)} {A : List (List (Box j))} {M : List (Box j)}
  {B : List (Box (j+1))} {D : List (Box j)} {V : List (List (Box (j+1)))} {P : List (Box (j+1))}

variable {C W : List (Sheet j)} {E R : List (Sheet (j+1))} {k : Nat}

def relax : {d : Nat} → Sheet d → Sheet d
  | 0, _ => ()
  | _+1, e => (match e.1 with | some (.one x) => some (.one x) | _ => none, relax e.2)

theorem plain_relax (e : Sheet j) : Plain (relax e) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    refine ⟨?_,ih _⟩
    cases h : e.1 with
    | none => simp [relax,h]
    | some s => cases s <;> simp [relax,h]

theorem relaxed {e : Sheet j} {b : Box j} (h : Matches e b) : Matches (relax e) b := by
  induction j with
  | zero => trivial
  | succ j ih =>
    refine ⟨?_,ih h.2⟩
    have a := h.1
    cases g : e.1 with
    | none => simpa [relax,g] using a
    | some s =>
      have he : b.1=s := by simpa [g] using a
      cases s <;> simp [relax,g,he,isPair]

theorem bridge (h : DawnMix.Mixed A.flatten M) (hs : Solid A) (ht : Tags C A)
    (p : Limit (C.map relax) [] k) : 2^j+groups A≤A.flatten.length+M.length+k := by
  have tc : Tags (C.map relax) A := by
    intro B hb t
    obtain ⟨e,he,hm⟩ := ht _ hb t
    exact ⟨_,List.mem_map.mpr ⟨_,he,rfl⟩,fun _ u => relaxed (hm _ u)⟩
  have := p hs tc (fun _ h => h) (mixed_filled h hs)
  simpa only [flatten_count,Greylag.size,List.length_nil,Nat.add_zero] using this

theorem plain_list (C : List (Sheet j)) : Simple (C.map relax) := by
  intro e he
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
  exact plain_relax _

theorem four_templates (h : DawnMix.Mixed A.flatten M) (hs : Solid A)
    (ht : Tags C A) (p : C.length≤4) : 2^j+groups A≤A.flatten.length+M.length :=
  bridge h hs ht (four_cold _ (plain_list C) (by simpa using p))

theorem five_templates (h : DawnMix.Mixed A.flatten M) (hs : Solid A)
    (ht : Tags C A) (p : C.length≤5) :
    2^j+groups A≤A.flatten.length+M.length+3 :=
  bridge h hs ht (five_cold _ (plain_list C) (by simpa using p))

end Ternary.Roller
