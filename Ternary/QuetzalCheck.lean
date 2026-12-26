import Ternary.QuetzalTwin

/-! The indegree check recovers the origin of each test point. -/
namespace Ternary.Quetzal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α : Type} {T : α → α → Bool} {L : List (Tile α)}
variable {a b c d e i j k l : α} {u v w : Tile α}

/-- The check bit at a vertex uses the indegree inside the displayed five-set. -/
def mark (T : α → α → Bool) (J : List α) (p : Tile α) (i : α) : Nat :=
  (((p i).getD false).toNat + (J.map fun k => (T k i).toNat).sum) % 2

def code (T : α → α → Bool) (J : List α) (p : Tile α) :=
  (J.map (mark T J p)).sum

theorem mark_perm (T : α → α → Bool) {J K : List α} (hp : J.Perm K) (p : Tile α) :
    mark T J p = mark T K p := by
  funext i
  unfold mark
  rw [(hp.map (fun k => (T k i).toNat)).sum_nat]

theorem code_perm (T : α → α → Bool) {J K : List α} (hp : J.Perm K) (p : Tile α) :
    code T J p = code T K p := by
  unfold code
  rw [mark_perm T hp p]
  exact (hp.map _).sum_nat

theorem Data.five_nd (h : Data L T) (g : Bow T a b c d e) :
    [a,b,c,d,e].Nodup := by
  simp [h.diff g.first.ab, h.diff g.first.bc, Ne.symm (h.diff g.first.ca),
    h.diff g.last.ab, h.diff g.last.bc, Ne.symm (h.diff g.last.ca), g.bd,g.be,g.cd,g.ce]

theorem mark_five (T : α → α → Bool) (a b c d e : α) (p : Tile α) (i : α) :
    mark T [a,b,c,d,e] p i =
    (((p i).getD false).toNat + ((T a i).toNat + ((T b i).toNat +
      ((T c i).toNat + ((T d i).toNat + (T e i).toNat))))) % 2 := by
  simp [mark]

variable {s : Bool} {p : Tile α}

theorem Gate.read (q : Gate T a b c d e s p) (h : Data L T) (g : Bow T a b c d e) :
    let f := mark T [a,b,c,d,e] p
    f a = (!s).toNat ∧ f b = 1 ∧ f c = 0 ∧ f d = 1 ∧ f e = 0 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [mark_five,Port.pa q,h.diag, h.rev g.first.ab,g.first.ca,h.rev g.last.ab,g.last.ca]
    cases s <;> decide
  · rw [mark_five,Port.pb q,g.first.ab,h.diag,h.rev g.first.bc,h.skew (Ne.symm g.bd),
      h.skew (Ne.symm g.be)]
    cases T b d <;> cases T b e <;> decide
  · rw [mark_five,Port.pc q,h.rev g.first.ca,g.first.bc,h.diag,h.skew (Ne.symm g.ce)]
    cases T d c <;> cases T c e <;> decide
  · rw [mark_five,Port.pd q,g.last.ab,h.skew g.cd,h.diag,h.rev g.last.bc]
    cases T b d <;> cases T d c <;> decide
  · rw [mark_five,Port.pe q,h.rev g.last.ca,g.last.bc,h.diag]
    cases T b e <;> cases T c e <;> decide

theorem Gate.total (q : Gate T a b c d e s p) (h : Data L T) (g : Bow T a b c d e) :
    code T [a,b,c,d,e] p = (!s).toNat + 2 := by
  obtain ⟨u,v,w,x,y⟩ := q.read h g
  simp [code,u,v,w,x,y]

theorem Gate.other (q : Gate T a b c d e s p) (h : Data L T) (g : Bow T a b c d e)
    (hi : Five a b c d e i) (ne : i ≠ a) :
    mark T [a,b,c,d,e] p i = (T a i).toNat := by
  obtain ⟨_,v,w,x,y⟩ := q.read h g
  rcases (hi.resolve_left ne) with u|u|u|u
  · rw [u,v,g.first.ab]; rfl
  · rw [u,w,h.rev g.first.ca]; rfl
  · rw [u,x,g.last.ab]; rfl
  · rw [u,y,h.rev g.last.ca]; rfl

end Ternary.Quetzal
