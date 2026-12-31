import Ternary.FrostbirdMatch

/-! Multiplicities and evaluation for a canonical list. -/
namespace Ternary.Starjay
open Cycle Lift
set_option maxHeartbeats 6880000
set_option maxRecDepth 6886

open Rustywing Amberwing Sandwing Waterdove Moonlark Icewing Riverlark Firewing Frostbird
variable {d k : Nat} {x y : Pt} {g : Table}


theorem missing {a i : Hue} (f : i≠a) (n : Nat) (ws : Weights)
    (h : 1 ≤ ws.length) (x : Pt) (e : x.length=ws.length) :
    (rows (batch a n ws)).count (paint i x) = 0 := by
  apply List.count_eq_zero_of_not_mem
  intro m
  obtain ⟨b,k,u⟩ := List.mem_map.mp m
  have p : Uniform a ws.length (unpack b) := ⟨length b,same_tag a n ws b k⟩
  rw [u] at p
  exact f (Finchlet.unique_label h (Finchlet.uniform_paint e) p)

theorem read_book (B : Hue → Nat) (ws : Weights) (t : 1≤ws.length)
    (i : Hue) (x : Pt) (e : x.length=ws.length) :
    lookup (rows (book B ws)) i x=formula B ws i x := by
  have v : rows (book B ws)=rows (batch 0 (B 0) ws) ++ rows (batch 1 (B 1) ws)
      ++ rows (batch 2 (B 2) ws) := by simp only [book,rows,List.map_append]
  rw [v,lookup,List.count_append,List.count_append]
  rcases hues i with rfl|rfl|rfl
  all_goals simp only [own B ws _ x e,
    missing (i:=0) (a:=1) (by decide) _ _ t x e,
    missing (i:=0) (a:=2) (by decide) _ _ t x e,
    missing (i:=1) (a:=0) (by decide) _ _ t x e,
    missing (i:=1) (a:=2) (by decide) _ _ t x e,
    missing (i:=2) (a:=0) (by decide) _ _ t x e,
    missing (i:=2) (a:=1) (by decide) _ _ t x e,Nat.add_zero,Nat.zero_add]

theorem entries (t : 1≤d) {L : List Tile} (u : ∀ b∈L, Canonical b)
    (x : Pt) (m : x.length=d) :
    sumAt L x=tri (fun i => lookup L i x) := by
  unfold lookup
  rw [←Windhover.all_tests]
  induction L with
  | nil => rfl
  | cons b L ih =>
    have a := Windhover.tests_le (by omega : 1≤x.length) b
    have e : Windhover.tests x b=inc b x := by
      by_cases v : Windhover.tests x b<inc b x
      · exact ((Windhover.actual v).2 (u b (by simp))).elim
      omega
    rw [at_cons,List.map_cons,List.sum_cons,e,ih (fun c k => u c (List.mem_cons_of_mem _ k))]

end Ternary.Starjay
