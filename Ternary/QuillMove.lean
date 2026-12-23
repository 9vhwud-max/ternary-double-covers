import Ternary.QuillPrice
import Ternary.QuillReorder

/-! Normalize one face by moving the whole cover; keep both other faces in the same frame. -/
namespace Ternary.Quill
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096


variable {s i j k l : Fin 5} {L : List (Box 5)} {x y : P4}

private theorem retotal (f : Box 5 → Box 5) (A : List (Box 5)) (w : Box 5 → Nat) :
    total (A.map f) w = total A (fun b => w (f b)) := by
  induction A with
  | nil => rfl
  | cons b A ih => simp only [List.map_cons,total_cons,ih]

private theorem same (L : List (Box 5)) (f : Box 5 → Box 5) (i j : Fin 5)
    (hf : ∀ a, axis (f a) i = axis a j) (v : Fin 3) :
    (restrictList (L.map f) i v).length = (restrictList L j v).length := by
  have a (A : List (Box 4)) : A.length = total A (fun _ => 1) :=
    by rw [total_const,Nat.one_mul]
  rw [a,a,restrict_total,restrict_total,retotal]
  simp only [hf]

theorem Broad.move (p : Broad L) (fr : Five s i j k l) :
    Broad (L.map (arrange s i j k l)) := by
  refine ⟨permute fr p.cover,by rw [List.length_map,p.count],?_⟩
  intro u v
  change Fin 5 at u
  rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 ∨ u=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · rw [same L (arrange s i j k l) 0 i (fun _ => rfl)]; exact p.wide _ _
  · rw [same L (arrange s i j k l) 1 j (fun _ => rfl)]; exact p.wide _ _
  · rw [same L (arrange s i j k l) 2 k (fun _ => rfl)]; exact p.wide _ _
  · rw [same L (arrange s i j k l) 3 l (fun _ => rfl)]; exact p.wide _ _
  · rw [same L (arrange s i j k l) 4 s (fun _ => rfl)]; exact p.wide _ _

theorem width_move (L : List (Box 5)) (s i j k l : Fin 5) :
    Birch.size (L.map (arrange s i j k l)) 4 = Birch.size L s := by
  have e := same L (arrange s i j k l) 4 s (fun _ => rfl)
  simp only [Birch.size,sum3,e]

def Achieves (x : P4) : Prop :=
  ∃ L : List (Box 5), Broad L ∧ Birch.size L 4 = 66 ∧
    ∃ v, table (restrictList L 4 v) = x

theorem attained (p : Broad L) : ∃ x, Achieves x := by
  obtain ⟨s,hs⟩ := p.pivot
  obtain ⟨i,j,k,l,fr,_⟩ := rolled s
  exact ⟨_,_,p.move fr,(width_move L s i j k l).trans hs,0,rfl⟩

theorem Achieves.registered (h : Achieves x) : x ∈ Aster.tables := by
  obtain ⟨L,p,e,v,rfl⟩ := h
  exact Aster.upper (restrict_double p.cover 4 v) ((p.force 4).2 e v)

private def turn0 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.2.1,B.1,B.2.2.1,B.2.2.2.1,())

theorem rotate0 : Achieves (swap0 x) ↔ Achieves x := by
  have move {x : P4} (h : Achieves x) : Achieves (swap0 x) := by
    obtain ⟨L,p,e,v,rfl⟩ := h
    have fr : Five 4 1 0 2 3 := by unfold Five; decide +kernel
    refine ⟨_,p.move fr,(width_move _ 4 1 0 2 3).trans e,v,?_⟩
    have ht (b : Box 4) (y : Word Bool 4) :
        Joint.atom (turn0 b) y = Joint.atom b (turn0 y) := by
      simp [Joint.atom,turn0]; ac_rfl
    have hf (y : Word Bool 4) :
        Joint.freq (restrictList (L.map (arrange 4 1 0 2 3)) 4 v) y =
        Joint.freq (restrictList L 4 v) (turn0 y) := by
      rw [Joint.freq,Joint.freq,restrict_total,restrict_total,retotal]
      apply congrArg (total L)
      funext a
      exact congrArg (fun f => (axis a 4).hit v * f) (ht (shrink a 4) y)
    simp only [table,swap0,Prod.mk.injEq]
    repeat' first | exact hf _ | constructor
  exact ⟨fun g => move g,move⟩

private def turn1 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.1,B.2.2.1,B.2.1,B.2.2.2.1,())

theorem rotate1 : Achieves (swap1 x) ↔ Achieves x := by
  have move {x : P4} (h : Achieves x) : Achieves (swap1 x) := by
    obtain ⟨L,p,e,v,rfl⟩ := h
    have fr : Five 4 0 2 1 3 := by unfold Five; decide +kernel
    refine ⟨_,p.move fr,(width_move _ 4 0 2 1 3).trans e,v,?_⟩
    have ht (b : Box 4) (y : Word Bool 4) :
        Joint.atom (turn1 b) y = Joint.atom b (turn1 y) := by
      simp [Joint.atom,turn1]; ac_rfl
    have hf (y : Word Bool 4) :
        Joint.freq (restrictList (L.map (arrange 4 0 2 1 3)) 4 v) y =
        Joint.freq (restrictList L 4 v) (turn1 y) := by
      rw [Joint.freq,Joint.freq,restrict_total,restrict_total,retotal]
      apply congrArg (total L)
      funext a
      exact congrArg (fun f => (axis a 4).hit v * f) (ht (shrink a 4) y)
    simp only [table,swap1,Prod.mk.injEq]
    repeat' first | exact hf _ | constructor
  exact ⟨fun g => move g,move⟩

private def turn2 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.1,B.2.1,B.2.2.2.1,B.2.2.1,())

theorem rotate2 : Achieves (swap2 x) ↔ Achieves x := by
  have move {x : P4} (h : Achieves x) : Achieves (swap2 x) := by
    obtain ⟨L,p,e,v,rfl⟩ := h
    have fr : Five 4 0 1 3 2 := by unfold Five; decide +kernel
    refine ⟨_,p.move fr,(width_move _ 4 0 1 3 2).trans e,v,?_⟩
    have ht (b : Box 4) (y : Word Bool 4) :
        Joint.atom (turn2 b) y = Joint.atom b (turn2 y) := by
      simp [Joint.atom,turn2]; ac_rfl
    have hf (y : Word Bool 4) :
        Joint.freq (restrictList (L.map (arrange 4 0 1 3 2)) 4 v) y =
        Joint.freq (restrictList L 4 v) (turn2 y) := by
      rw [Joint.freq,Joint.freq,restrict_total,restrict_total,retotal]
      apply congrArg (total L)
      funext a
      exact congrArg (fun f => (axis a 4).hit v * f) (ht (shrink a 4) y)
    simp only [table,swap2,Prod.mk.injEq]
    repeat' first | exact hf _ | constructor
  exact ⟨fun g => move g,move⟩

private theorem Achieves.turn0 (h : Achieves x) : Achieves (swap0 x) := rotate0.mpr h
private theorem Achieves.turn1 (h : Achieves x) : Achieves (swap1 x) := rotate1.mpr h
private theorem Achieves.turn2 (h : Achieves x) : Achieves (swap2 x) := rotate2.mpr h

theorem transport (m : y ∈ orbit x) : Achieves y ↔ Achieves x := by
  simp only [orbit,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨fun h => h,fun h => h⟩
  · exact ⟨fun h => h.turn2,fun h => h.turn2⟩
  · exact ⟨fun h => h.turn1,fun h => h.turn1⟩
  · exact ⟨fun h => h.turn2.turn1,fun h => h.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2,fun h => h.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2,fun h => h.turn2.turn1.turn2⟩
  · exact ⟨fun h => h.turn0,fun h => h.turn0⟩
  · exact ⟨fun h => h.turn2.turn0,fun h => h.turn0.turn2⟩
  · exact ⟨fun h => h.turn1.turn0,fun h => h.turn0.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn0,fun h => h.turn0.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2.turn0,fun h => h.turn0.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2.turn0,fun h => h.turn0.turn2.turn1.turn2⟩
  · exact ⟨fun h => h.turn0.turn1,fun h => h.turn1.turn0⟩
  · exact ⟨fun h => h.turn2.turn0.turn1,fun h => h.turn1.turn0.turn2⟩
  · exact ⟨fun h => h.turn1.turn0.turn1,fun h => h.turn1.turn0.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn0.turn1,fun h => h.turn1.turn0.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2.turn0.turn1,fun h => h.turn1.turn0.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2.turn0.turn1,fun h => h.turn1.turn0.turn2.turn1.turn2⟩
  · exact ⟨fun h => h.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0⟩
  · exact ⟨fun h => h.turn2.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn2⟩
  · exact ⟨fun h => h.turn1.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn1.turn2⟩
  · exact ⟨fun h => h.turn1.turn2.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn2.turn1⟩
  · exact ⟨fun h => h.turn2.turn1.turn2.turn0.turn1.turn2,fun h => h.turn2.turn1.turn0.turn2.turn1.turn2⟩

end Ternary.Quill
