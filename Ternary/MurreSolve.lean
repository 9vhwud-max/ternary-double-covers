import Ternary.MurrePorts

/-! Every positive one-or-two demand of even weight is a multiset of edges. -/
namespace Ternary.Murre
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Lapwing
open scoped Classical
variable {d k m : Nat} {α : Type}

def fan (A B C : List (Box d)) :=
  tile (Side.one 0) A ++ tile (Side.one 1) B ++ tile (Side.one 2) C

theorem fan_dims {A B C : List (Box d)} (a : Dims A) (b : Dims B) (c : Dims C) :
    Dims (fan A B C) :=
  dim_join (dim_join (dim_lift a _) (dim_lift b _)) (dim_lift c _)

theorem assemble {f : Point (d+1) → Nat} {p : Point (d+1)} {q : Point d}
    (h : ∀ i, Ports f p q i) :
    Match f (fun x => weight f % 2 * pin p x) := by
  obtain ⟨A,a,e⟩ := h 0
  obtain ⟨B,b,g⟩ := h 1
  obtain ⟨C,c,k⟩ := h 2
  refine ⟨fan A B C ++ bars q (carry f p),dim_join (fan_dims a b c) (bar_dim _ _),?_⟩
  intro x
  have y : weight f % 2 * pin p x = requests f p x.1 * pin p.2 x.2 := by
    change weight f % 2 * ((Side.one p.1).hit x.1 * pin p.2 x.2) = _
    exact (Nat.mul_assoc _ _ _).symm
  dsimp only
  rw [join_tally,bar_load _ _ (carry_balance f p),y,fan,join_tally,join_tally,
      tile_tally,tile_tally,tile_tally,Nat.add_assoc,Nat.add_comm (carry f p x.1 * _)]
  change _ = Row f x.1 x.2
  have t : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 := by omega
  rcases t with t|t|t
  · simpa [t,Side.hit] using e x.2
  · simpa [t,Side.hit] using g x.2
  · simpa [t,Side.hit] using k x.2

theorem solve (f : Point (d+1) → Nat) (v : Valid f) : OpenAt f := by
  induction d with
  | zero => exact start f v
  | succ d ih =>
    intro p
    have s (i) : OpenAt (Row f i) := ih _ (fun x => v (i,x))
    obtain ⟨_,h⟩ := align v p s
    exact assemble h

theorem exact_edges (f : Point (d+1) → Nat) (v : Valid f) (e : weight f % 2 = 0) :
    ∃ A : List (Box (d+1)), Dims A ∧ ∀ x, tally A x = f x := by
  obtain ⟨A,a,h⟩ := solve f v (blank _)
  exact ⟨A,a,fun x => by simpa [e] using h x⟩

end Ternary.Murre
