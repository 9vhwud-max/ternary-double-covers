import Ternary.RustywingMass

/-! Incidence totals for the three binary faces and the three corners. -/
namespace Ternary.Rustywing
open Cycle Lift
set_option maxHeartbeats 6550000
set_option maxRecDepth 6556

variable {d : Nat}

theorem at_cons (b : Tile) (L : List Tile) (x : Pt) :
    sumAt (b::L) x = inc b x + sumAt L x := rfl

theorem sum_product (p : Hue → Nat) {L : List Tile}
    (h : ∀ b∈L, b.length=d) :
    integral p d (sumAt L) = (L.map (product p)).sum := by
  induction L with
  | nil =>
    have u := const (d:=d) (f:=sumAt []) (t:=0) p (fun _ _ => rfl)
    simpa using u
  | cons a L ih =>
    have e := h a (by simp)
    have q : integral p d (inc a) = product p a := e ▸ on_box p a
    have k := ih (fun b v => h b (List.mem_cons_of_mem _ v))
    change integral p d (fun x => inc a x + sumAt L x) = product p a + (L.map (product p)).sum
    rw [add,q,k]

theorem law (p : Hue → Nat) {L : List Tile} (u : Exact d L) :
    (L.map (product p)).sum = (tri p)^d * 2 := by
  rw [←sum_product p u.1]
  exact const p u.2

def edge (i : Hue) := (Side.omitOne i).hit
def tip (i : Hue) := (Side.one i).hit

theorem size_edge (i : Hue) : tri (edge i) = 2 := by
  revert i
  decide

theorem size_tip (i : Hue) : tri (tip i) = 1 := by
  revert i
  decide

def faces (b : Tile) := tri (fun i => product (edge i) b)
def corners (b : Tile) := tri (fun i => product (tip i) b)

theorem tri_sum {α : Type} (L : List α) (f : Hue → α → Nat) :
    (L.map (fun b => tri fun i => f i b)).sum = tri (fun i => (L.map (f i)).sum) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [tri,List.map_cons,List.sum_cons]
    omega

theorem credits {L : List Tile} (u : Exact d L) :
    (L.map faces).sum = 6*2^d ∧ (L.map corners).sum = 6 := by
  unfold faces corners
  rw [tri_sum L (fun i => product (edge i)),tri_sum L (fun i => product (tip i))]
  unfold tri
  simp only [law _ u,size_tip,size_edge,Nat.one_pow]
  constructor
  · grind
  · exact True.intro

end Ternary.Rustywing
