import Ternary.CedarFrontier

/-! Join lower bounds in the same ten positions indexed by complementary pairs. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def ternary (x : Grid) : Edges :=
  (x.2.2.2.1.1,
   x.2.2.1.2.1,
   x.2.1.2.2.1,
   x.1.2.2.2.1,
   x.2.2.1.1.2,
   x.2.1.2.1.2,
   x.1.2.2.1.2,
   x.2.1.1.2.2,
   x.1.2.1.2.2,
   x.1.1.2.2.2)

def extend (i : Fin 5) (v : Bits) : Edges :=
  match i.val with
  | 0 => (0,0,0,0,v.2.2.2.2.2,v.2.2.2.2.1,v.2.2.2.1,v.2.2.1,v.2.1,v.1)
  | 1 => (0,v.2.2.2.2.2,v.2.2.2.2.1,v.2.2.2.1,0,0,0,v.2.2.1,v.2.1,v.1)
  | 2 => (v.2.2.2.2.2,0,v.2.2.2.2.1,v.2.2.2.1,0,v.2.2.1,v.2.1,0,0,v.1)
  | 3 => (v.2.2.2.2.2,v.2.2.2.2.1,0,v.2.2.2.1,v.2.2.1,0,v.2.1,0,v.1,0)
  | _ => (v.2.2.2.2.2,v.2.2.2.2.1,v.2.2.2.1,0,v.2.2.1,v.2.1,0,v.1,0,0)

def Under (a b : Edges) : Prop :=
  a.1 ≤ b.1 ∧
  a.2.1 ≤ b.2.1 ∧
  a.2.2.1 ≤ b.2.2.1 ∧
  a.2.2.2.1 ≤ b.2.2.2.1 ∧
  a.2.2.2.2.1 ≤ b.2.2.2.2.1 ∧
  a.2.2.2.2.2.1 ≤ b.2.2.2.2.2.1 ∧
  a.2.2.2.2.2.2.1 ≤ b.2.2.2.2.2.2.1 ∧
  a.2.2.2.2.2.2.2.1 ≤ b.2.2.2.2.2.2.2.1 ∧
  a.2.2.2.2.2.2.2.2.1 ≤ b.2.2.2.2.2.2.2.2.1 ∧
  a.2.2.2.2.2.2.2.2.2 ≤ b.2.2.2.2.2.2.2.2.2

def meetCost (a b : Edges) : Edges :=
  (max a.1 b.1,
   max a.2.1 b.2.1,
   max a.2.2.1 b.2.2.1,
   max a.2.2.2.1 b.2.2.2.1,
   max a.2.2.2.2.1 b.2.2.2.2.1,
   max a.2.2.2.2.2.1 b.2.2.2.2.2.1,
   max a.2.2.2.2.2.2.1 b.2.2.2.2.2.2.1,
   max a.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.1,
   max a.2.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2.1,
   max a.2.2.2.2.2.2.2.2.2 b.2.2.2.2.2.2.2.2.2)

theorem join_under {a b c} (h : Under a c) (k : Under b c) : Under (meetCost a b) c := by
  simp only [Under,meetCost,Nat.max_le] at *
  exact ⟨⟨h.1,k.1⟩,
    ⟨h.2.1,k.2.1⟩,
    ⟨h.2.2.1,k.2.2.1⟩,
    ⟨h.2.2.2.1,k.2.2.2.1⟩,
    ⟨h.2.2.2.2.1,k.2.2.2.2.1⟩,
    ⟨h.2.2.2.2.2.1,k.2.2.2.2.2.1⟩,
    ⟨h.2.2.2.2.2.2.1,k.2.2.2.2.2.2.1⟩,
    ⟨h.2.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2.1⟩,
    ⟨h.2.2.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2.2.1⟩,
    ⟨h.2.2.2.2.2.2.2.2.2,k.2.2.2.2.2.2.2.2.2⟩⟩

theorem under6 {i : Fin 5} {v : Bits} {x : Grid}
    (h : le6 v (six (project x i).2) = true) :
    Under (extend i v) (ternary x) := by
  simp only [le6,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,f,e,d,c,b,a⟩
  · exact ⟨Nat.zero_le _,f,e,d,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,c,b,a⟩
  · exact ⟨f,Nat.zero_le _,e,d,Nat.zero_le _,c,b,Nat.zero_le _,Nat.zero_le _,a⟩
  · exact ⟨f,e,Nat.zero_le _,d,c,Nat.zero_le _,b,Nat.zero_le _,a,Nat.zero_le _⟩
  · exact ⟨f,e,d,Nat.zero_le _,c,b,Nat.zero_le _,a,Nat.zero_le _,Nat.zero_le _⟩

def weight10 (t : Edges) := t.1+t.2.1+t.2.2.1+t.2.2.2.1+t.2.2.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2

def limits (t : Edges) := decide (weight10 t ≤ 14) &&
  decide (t.1+t.2.1+t.2.2.1+t.2.2.2.1 ≤ 7) &&
  decide (t.1+t.2.2.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.1 ≤ 7) &&
  decide (t.2.1+t.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1 ≤ 7) &&
  decide (t.2.2.1+t.2.2.2.2.2.1+t.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2 ≤ 7) &&
  decide (t.2.2.2.1+t.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.1+t.2.2.2.2.2.2.2.2.2 ≤ 6)

theorem limits_under {a b : Edges} (h : Under a b) (k : limits b = true) :
    limits a = true := by
  simp only [limits,Bool.and_eq_true,decide_eq_true_eq] at k ⊢
  obtain ⟨⟨⟨⟨⟨k0,k1⟩,k2⟩,k3⟩,k4⟩,k5⟩ := k
  exact ⟨⟨⟨⟨⟨Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2.1) h.2.2.2.1) h.2.2.2.2.1) h.2.2.2.2.2.1) h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.2.2) k0,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.1 h.2.1) h.2.2.1) h.2.2.2.1) k1⟩,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.1 h.2.2.2.2.1) h.2.2.2.2.2.1) h.2.2.2.2.2.2.1) k2⟩,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.2.1 h.2.2.2.2.1) h.2.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.2.1) k3⟩,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.2.2.1 h.2.2.2.2.2.1) h.2.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.2.2) k4⟩,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.2.2.2.1 h.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.2.1) h.2.2.2.2.2.2.2.2.2) k5⟩

def coverCosts (t : Edges) :=
  ∀ i : Fin 5, ∃ d ∈ minima i, Under (extend i d) t

theorem frontier_ok {x : Grid} (h : Actual x) (k : rim x = seed 5 pairs8)
    (w : ∀ i, widthOf (project x i) = 67) : coverCosts (ternary x) := by
  intro i
  have f : secure (rim (project x i)) (minima i) = true := by
    rw [project_rim,k]
    exact safe i
  obtain ⟨d,m,u⟩ := secure_ok f (h.face i) (w i)
  exact ⟨d,m,under6 u⟩

end Ternary.Cedar
