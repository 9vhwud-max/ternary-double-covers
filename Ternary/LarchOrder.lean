import Ternary.LarchSplit

/-! Transfer the strict costs of earlier cuts through the pivot permutation. -/
namespace Ternary.Larch
open Lower Chart Joint Zinc Birch Support Xylem Wren Cedar
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

variable {L : List (Box 5)} {q : Edges}

def rel (i j : Fin 5) : Fin 5 :=
  if j < i then j else if j = i then 4 else ⟨j.val-1,by omega⟩

theorem recover_axis (i j : Fin 5) (b : Box 5) : axis (roll i b) (rel i j) = axis b j := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    rfl

theorem recover_size (A : List (Box 5)) (i j : Fin 5) :
    Birch.size (A.map (roll i)) (rel i j) = Birch.size A j := by
  rw [count_cut,count_cut]
  induction A with
  | nil => rfl
  | cons b A ih => simp only [List.map_cons,total_cons,recover_axis,ih]

theorem recover_width (h : Double L) (e : Exceptional L) (i j : Fin 5) :
    widthOf (project (project (grid L) i) (rel i j)) = Birch.size L j := by
  have u : Double (L.map (roll i)) ∧ Exceptional (L.map (roll i)) := by
    obtain ⟨a,b,c,d,f,v⟩ := rolled i
    rw [v]
    exact ⟨permute f h,by simpa only [Exceptional,List.length_map,ordered_ranks f] using e⟩
  rw [← roll_grid,sizes u.1 u.2,recover_size]

def Chain (q : Edges) : List (Fin 5) → List (Fin 5) → Prop
  | _, [] => True
  | before, i::is =>
    Forbid q i (before.map (rel i)) ∧ Chain q (i::before) is

theorem dismiss (h : Double L) (e : Exceptional L) (s : Xi L 4 = 3)
    (g : low L = q) (c : C L 2 = 10)
    (order : List (Fin 5)) {before} (chain : Chain q before order)
    (p : ∀ j ∈ before, 67 ≤ Birch.size L j) :
    ∀ j ∈ order, 67 ≤ Birch.size L j := by
  induction order generalizing before with
  | nil => simp
  | cons i is ih =>
    rw [Chain] at chain
    have cost : 67 ≤ Birch.size L i := by
      have lb := (exact_faces h e.2.1 e.2.2.1 (by omega) i).1
      apply Nat.le_of_not_gt
      intro v
      apply stop chain.1 h e s g (by omega) _ c
      rintro k hk
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
      rw [recover_width h e]
      exact p _ hj
    have prior : ∀ j ∈ i::before, 67 ≤ Birch.size L j := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|a
      · exact cost
      exact p _ a
    intro j hj
    rcases List.mem_cons.mp hj with rfl|a
    · exact cost
    exact ih chain.2 prior _ a

def Forbidden (q : Edges) : Prop :=
  ∃ order : List (Fin 5), (∀ i, i ∈ order) ∧ Chain q [] order

theorem rule (h : Double L) (e : Exceptional L) (s : Xi L 4 = 3)
    (c : C L 2 = 10) (k : Forbidden (low L)) : False := by
  obtain ⟨order,m,g⟩ := k
  rcases pivot h e with ⟨i,t⟩|z
  · have := dismiss h e s rfl c order g (by simp) i (m i)
    have eq : Birch.size L i = 66 := by simp [Birch.size,sum3,t]
    omega
  have := z.1
  omega

end Ternary.Larch
