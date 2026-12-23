import Ternary.WrenOrbit

/-! Thirteen actual lists. The digits 0,1,2 are singleton letters;
3,4,5 denote omitted letters 0,1,2. The lists include repetitions. -/
namespace Ternary.Wren
open Lower Chart Joint
set_option maxHeartbeats 2600000

open Support (P3)

private def side (v : Nat) : Side :=
  if h : v < 3 then .one ⟨v,h⟩ else .omitOne ⟨v%3,by omega⟩

private def box (u : Nat) : Box 3 :=
  (side (u/100), side (u/10%10), side (u%10), ())

private def samples : List (List (Box 3)) :=
  [[13,14,15,43,44,45,303,304,305,333,334,335],
   [13,14,15,43,44,45,330,333,340,343,350,353],
   [13,14,15,43,43,330,333,343,350,353,440,540],
   [23,25,34,114,330,333,340,343,450,453,504,551],
   [23,24,25,330,333,340,343,450,453,550,551,552],
   [32,32,103,104,105,333,334,403,404,405,435,535],
   [5,23,24,35,151,250,330,333,340,343,453,554],
   [23,24,25,130,230,333,340,343,450,453,550,553],
   [23,24,25,52,52,302,302,333,334,345,455,555],
   [10,10,33,44,45,53,303,304,305,333,334,335],
   [25,33,34,115,202,202,333,334,345,455,503,504],
   [23,23,100,100,330,333,343,440,450,453,530,553],
   [22,22,110,110,201,201,333,344,435,454,545,553]].map (List.map box)

private def full (L : List (Box 3)) : Bool :=
  decide (L.length = 12 ∧ ∀ i j k : Fin 3, tally L (i,j,k,()) = 2)

set_option maxHeartbeats 12000000 in
private theorem checked : samples.map view = atlas ∧ samples.all full = true := by
  decide +kernel

theorem twelve_realized (u : P3) (mem : u ∈ atlas) :
    ∃ L : List (Box 3), Double L ∧ L.length = 12 ∧ view L = u := by
  rw [← checked.1] at mem
  obtain ⟨L,hl,eq⟩ := List.mem_map.mp mem
  have hv := of_decide_eq_true (List.all_eq_true.mp checked.2 L hl)
  exact ⟨L,fun x => hv.2 x.1 x.2.1 x.2.2.1,hv.1,eq⟩

/-- Exactly 13 orbits of *pair-support count tables*, not orbits of
covers. The upper and lower assertions both use actual double covers. -/
theorem twelve :
    atlas.length = 13 ∧ atlas.Pairwise (fun u v => v ∉ relabel u) ∧
    (∀ L : List (Box 3), Double L → L.length = 12 → hits (view L) = true) ∧
    (∀ u ∈ atlas, ∃ L : List (Box 3), Double L ∧ L.length = 12 ∧ view L = u) :=
  ⟨different.1,different.2,fun _ => twelve_upper,twelve_realized⟩

end Ternary.Wren
