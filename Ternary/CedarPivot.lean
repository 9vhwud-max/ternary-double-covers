import Ternary.CedarGrid

/-! Choose an actual cut, move it to the last position and preserve all thirty-two entries. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def roll (i : Fin 5) : Box 5 → Box 5 :=
  match i.val with
  | 0 => arrange 0 1 2 3 4
  | 1 => arrange 1 0 2 3 4
  | 2 => arrange 2 0 1 3 4
  | 3 => arrange 3 0 1 2 4
  | _ => arrange 4 0 1 2 3

theorem rolled (i : Fin 5) : ∃ p q r t, Five i p q r t ∧ roll i = arrange i p q r t := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,2,3,4,by unfold Five; decide +kernel,rfl⟩
  · exact ⟨0,2,3,4,by unfold Five; decide +kernel,rfl⟩
  · exact ⟨0,1,3,4,by unfold Five; decide +kernel,rfl⟩
  · exact ⟨0,1,2,4,by unfold Five; decide +kernel,rfl⟩
  · exact ⟨0,1,2,3,by unfold Five; decide +kernel,rfl⟩

theorem roll_grid (L : List (Box 5)) (i : Fin 5) :
    grid (L.map (roll i)) = project (grid L) i := by
  have e (x : Box 5) : axis (roll i x) 4 = axis x i ∧ shrink (roll i x) 4 = shrink x i := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      exact ⟨rfl,rfl⟩
  have key (b : Bool) (m : Word Bool 4) :
      Joint.freq (L.map (roll i)) (Joint.insert 4 b m) =
      Joint.freq L (Joint.insert i b m) := by
    induction L with
    | nil => rfl
    | cons x L ih =>
      unfold Joint.freq at *
      rw [List.map_cons,total_cons,total_cons,ih,atom_insert,atom_insert,(e x).1,(e x).2]
  rw [project_grid]
  simp only [grid,part5,Prod.mk.injEq]
  repeat' first | exact key _ _ | constructor

theorem projected {L : List (Box 5)} (h : Double L) (e : Exceptional L) (i : Fin 5) :
    Actual (project (grid L) i) ∧ levels (project (grid L) i) = levels (grid L) := by
  rw [← roll_grid]
  obtain ⟨p,q,r,t,f,v⟩ := rolled i
  rw [v]
  constructor
  · apply actual (permute f h)
    simpa only [Exceptional,List.length_map,ordered_ranks f] using e
  simp only [levels_eq,ordered_ranks f]

/-- Keep the given point count, single and two-axis data, and the top entry. -/
def rim (x : Grid) : Grid :=
  (((((x.1.1.1.1.1,x.1.1.1.1.2),(x.1.1.1.2.1,x.1.1.1.2.2)),
   ((x.1.1.2.1.1,x.1.1.2.1.2),(x.1.1.2.2.1,0))),
   (((x.1.2.1.1.1,x.1.2.1.1.2),(x.1.2.1.2.1,0)),
   ((x.1.2.2.1.1,0),(0,0)))),
   ((((x.2.1.1.1.1,x.2.1.1.1.2),(x.2.1.1.2.1,0)),
   ((x.2.1.2.1.1,0),(0,0))),
   (((x.2.2.1.1.1,0),(0,0)),
   ((0,0),(0,x.2.2.2.2.2)))))

def seed (z : Nat) : Edges → Grid
  | (a0,a1,a2,a3,a4,a5,a6,a7,a8,a9) =>
    (((((0,0),(0,a0)),
     ((0,a1),(a4,0))),
     (((0,a2),(a5,0)),
     ((a7,0),(0,0)))),
     ((((3,a3),(a6,0)),
     ((a8,0),(0,0))),
     (((a9,0),(0,0)),
     ((0,0),(0,z)))))

theorem project_rim (x : Grid) (i : Fin 5) :
    rim (project x i) = project (rim x) i := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> rfl

theorem seed_eq {L : List (Box 5)} (e : Exceptional L) (v : Xi L 4 = 3) :
    rim (grid L) = seed (C L 5) (low L) := by
  have o := sum_Xi L
  change Xi L 0 + (Xi L 1 + (Xi L 2 + (Xi L 3 + (Xi L 4 + 0)))) = C L 1 at o
  have := e.2.2.1
  have z : singles5 (grid L) = (0,0,0,0,3) := by
    rw [singles_eq]
    simp only [Prod.mk.injEq]
    omega
  have m := levels_eq L
  simp only [levels,c40,c44,Prod.mk.injEq,e.2.1] at m
  simp only [singles5,Prod.mk.injEq] at z
  rw [← surface_eq]
  simp only [rim,surface,seed,z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2,m.1,m.2.2.2.2.2]

theorem framed {L : List (Box 5)} (h : Double L) (e : Exceptional L)
    (t : ∃ i, Birch.size L i = 66) (v : Xi L 4 = 3) :
    ∃ (i : Fin 5) (u : Grid), Actual u ∧ widthOf u = 66 ∧
      rim u = project (seed (C L 5) (low L)) i ∧
      levels u = (C L 0,C L 1,C L 2,C L 3,C L 4,C L 5) := by
  obtain ⟨i,hi⟩ := t
  exact ⟨i,_,(projected h e i).1,(sizes h e i).trans hi,
    (project_rim _ _).trans (congrArg (fun x => project x i) (seed_eq e v)),
    (projected h e i).2.trans (levels_eq _)⟩

end Ternary.Cedar
