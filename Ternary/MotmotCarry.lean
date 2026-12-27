import Ternary.MotmotAccount

/-! Transfer incoming cardinality and outgoing prices along a single injection. -/
namespace Ternary.Motmot
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Active DawnMix HaloAxis HaloLiftAxis SupportCode
open Active.Refine Active.Refine.Foot.Offset.Carrier
open KiteCore KiteFace Quartz Greylag Hoopoe Jackdaw Hawfinch Icterine Jay Kea Lyrebird
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem move_total {α β : Type} (T : List α) (f : α → β) (p : β → Nat) :
    total (T.map f) p = total T (fun x => p (f x)) := by
  induction T with
  | nil => rfl
  | cons a T ih => rw [List.map_cons,total_cons,total_cons,ih]

variable {n : Nat} {B N : List (Box (n+1))} {f : Fin (n+1) → Fin d}
  {r : Box d → Box (n+1)} {T : List (Fin (n+1))}

theorem count_map (p : Frame A B f r) (a : Axes B T) : (T.map f).Nodup := by
  have g := a.1
  clear a
  induction T with
  | nil => simp
  | cons y T ih =>
    obtain ⟨e,h⟩ := List.nodup_cons.mp g
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_,ih h⟩
    intro z
    obtain ⟨u,m,w⟩ := List.mem_map.mp z
    exact e ((p.inj w) ▸ m)

theorem four_orig (g : Minimal B N) (a : Axes B T) : 4≤(T.map f).length := by
  obtain ⟨i,j,k,t,hi,hj,hk,ht,o,b,c,x,y,z⟩ := group_size g.many
  have q : [i,j,k,t].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.nodup_nil,
      List.not_mem_nil,not_false_eq_true,and_true,not_or]
    grind
  rw [List.length_map]
  apply q.length_le_of_subset
  intro l hl
  apply (a.2 _).mpr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl|rfl|rfl|rfl <;> assumption

theorem out_orig (p : Frame A B f r) (g : Minimal B N) (a : Axes B T)
    (i) (hi : i∈T) :
    due A (T.map f) (f i) ≤ total (T.map f) (rate A (Flow B N T f) (f i)) := by
  rw [move_total]
  apply Nat.le_trans (price_frame p g a i)
  apply Nat.le_trans (row_bound g ((a.2 _).mp hi) T (fun j => (a.2 j).mpr))
  apply total_le
  intro j hj
  have z := flow_iff (N:=N) p hi hj
  unfold bill rate
  by_cases t : Exit B N i j
  · rw [ite_eq_left t,ite_eq_left (z.mpr t)]
    exact fee_frame p i j
  rw [ite_eq_right t];omega

theorem in_orig (p : Frame A B f r) (g : Minimal B N) (a : Axes B T)
    (j) (hj : j∈T) :
    ((T.map f).filter (fun i => decide (Flow B N T f i (f j)))).length+2≤singlesAt A (f j) := by
  let V := T.filter (fun i => decide (Exit B N i j))
  have n : V.Nodup := List.Pairwise.filter _ a.1
  have x (i) (hi : i∈V) : Sends B i j :=
    g.signal (of_decide_eq_true (List.mem_filter.mp hi).2)
  have l := incoming_bound g.even ((a.2 _).mp hj) n x
  have m : ((T.map f).filter (fun i => decide (Flow B N T f i (f j)))).length≤V.length := by
    unfold V
    rw [←count_filter,←count_filter,move_total]
    apply total_le
    intro i hi
    have z := flow_iff (N:=N) p hi hj
    simp only [decide_eq_true_eq,z,Nat.le_refl]
  have := singles_frame p j
  omega

end Ternary.Motmot
