import Ternary.StarjayEntries

/-! Recovering the full multiset and realizing the level. -/
namespace Ternary.Starjay
open Cycle Lift
set_option maxHeartbeats 6880000
set_option maxRecDepth 6886

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing Frostbird
variable {d k : Nat} {x y : Pt} {g : Table}


theorem pointwise (B : Hue → Nat) (ws : Weights) (t : 1≤ws.length)
    (x : Pt) (e : x.length=ws.length) :
    sumAt (rows (book B ws)) x = weight B ws := by
  rw [entries t (flat B ws) x e]
  simp only [read_book B ws t _ x e]
  exact (Riverlark.valid B ws).cover x e

theorem realize (B : Hue → Nat) (ws : Weights) (t : 1≤ws.length)
    (x : Point ws.length) : tally (book B ws) x = weight B ws := by
  have k := pointwise B ws t (unpack x) (length x)
  simp only [sumAt,rows,List.map_map,Function.comp_def,point] at k
  exact k

theorem match_counts {L R : List Tile} (h : ∀ b∈L, b.length=d ∧ Canonical b)
    (m : ∀ b∈R, b.length=d ∧ Canonical b)
    (q : ∀ a x, x.length=d → lookup L a x=lookup R a x) : L.Perm R := by
  apply Finchlet.by_count
  intro b
  by_cases k : b.length=d ∧ Canonical b
  · obtain ⟨x,l,z⟩ := Emutail.inhabit b
    obtain ⟨i,p⟩ := Sandwing.unique k.2 z
    rw [p]
    exact q i x (l.trans k.1)
  rw [List.count_eq_zero_of_not_mem (show b∉L from fun j => k (h b j)),
    List.count_eq_zero_of_not_mem (show b∉R from fun j => k (m b j))]

theorem recover {L : List Tile} (t : 1≤d) (e : ∀ b∈L, b.length=d ∧ Canonical b)
    {B : Hue → Nat} {ws : Weights} (h : Represents d k (lookup L) B ws) :
    L.Perm (rows (book B ws)) := by
  have l := h.1
  subst d
  refine match_counts e ?_ ?_
  · intro b v
    have p := flat B ws b v
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp v
    exact ⟨length u,p⟩
  intro a x v
  rw [h.2.2.2 a x v,read_book B ws t a x v]

end Ternary.Starjay
