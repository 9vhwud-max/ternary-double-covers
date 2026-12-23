import Ternary.MallowTrio

/-! Modular analogue of the Xylem adjacent-swap reduction. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

private def turn0 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.2.1,B.1,B.2.2.1,B.2.2.2.1,())

theorem realize0 {L : List (Box 4)} (h : Modular L) :
    ∃ A : List (Box 4), Modular A ∧ A.length=L.length ∧ table A = swap0 (table L) := by
  have he (b : Box 4) (x : Window 4) : vol x (turn0 b) = vol (turn0 x) b := by
    simp [vol,turn0]; ac_rfl
  have ht (b : Box 4) (y : Word Bool 4) :
      Joint.atom (turn0 b) y = Joint.atom b (turn0 y) := by
    simp [Joint.atom,turn0]; ac_rfl
  have hf (y : Word Bool 4) :
      Joint.freq (L.map turn0) y = Joint.freq L (turn0 y) := by
    unfold Joint.freq total
    rw [List.map_map]
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => ht b y))
  refine ⟨L.map turn0,?_,by rw [List.length_map],?_⟩
  · intro x
    unfold total
    rw [List.map_map]
    refine Eq.trans (congrArg (fun n : Nat => n%4) ?_) (h (turn0 x))
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => he b x))
  · simp only [table,swap0, Prod.mk.injEq]
    repeat' first | exact hf _ | constructor

private def turn1 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.1,B.2.2.1,B.2.1,B.2.2.2.1,())

theorem realize1 {L : List (Box 4)} (h : Modular L) :
    ∃ A : List (Box 4), Modular A ∧ A.length=L.length ∧ table A = swap1 (table L) := by
  have he (b : Box 4) (x : Window 4) : vol x (turn1 b) = vol (turn1 x) b := by
    simp [vol,turn1]; ac_rfl
  have ht (b : Box 4) (y : Word Bool 4) :
      Joint.atom (turn1 b) y = Joint.atom b (turn1 y) := by
    simp [Joint.atom,turn1]; ac_rfl
  have hf (y : Word Bool 4) :
      Joint.freq (L.map turn1) y = Joint.freq L (turn1 y) := by
    unfold Joint.freq total
    rw [List.map_map]
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => ht b y))
  refine ⟨L.map turn1,?_,by rw [List.length_map],?_⟩
  · intro x
    unfold total
    rw [List.map_map]
    refine Eq.trans (congrArg (fun n : Nat => n%4) ?_) (h (turn1 x))
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => he b x))
  · simp only [table,swap1, Prod.mk.injEq]
    repeat' first | exact hf _ | constructor

private def turn2 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.1,B.2.1,B.2.2.2.1,B.2.2.1,())

theorem realize2 {L : List (Box 4)} (h : Modular L) :
    ∃ A : List (Box 4), Modular A ∧ A.length=L.length ∧ table A = swap2 (table L) := by
  have he (b : Box 4) (x : Window 4) : vol x (turn2 b) = vol (turn2 x) b := by
    simp [vol,turn2]; ac_rfl
  have ht (b : Box 4) (y : Word Bool 4) :
      Joint.atom (turn2 b) y = Joint.atom b (turn2 y) := by
    simp [Joint.atom,turn2]; ac_rfl
  have hf (y : Word Bool 4) :
      Joint.freq (L.map turn2) y = Joint.freq L (turn2 y) := by
    unfold Joint.freq total
    rw [List.map_map]
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => ht b y))
  refine ⟨L.map turn2,?_,by rw [List.length_map],?_⟩
  · intro x
    unfold total
    rw [List.map_map]
    refine Eq.trans (congrArg (fun n : Nat => n%4) ?_) (h (turn2 x))
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => he b x))
  · simp only [table,swap2, Prod.mk.injEq]
    repeat' first | exact hf _ | constructor

theorem sorted21 (B : P4) (sz : mass4 B = 21)
    (h0 : potential B ≤ potential (swap0 B))
    (h1 : potential B ≤ potential (swap1 B))
    (h2 : potential B ≤ potential (swap2 B)) : ordered B = true := by
  obtain ⟨a,i,j,k,l,p,q,r,s,t,u,v,w,x,y,z,rfl⟩ := form_exists B
  change normal i j k l p q r s t u = true
  unfold normal
  apply decide_eq_true
  simp only [potential,swap0,swap1,swap2,form] at h0 h1 h2
  simp only [mass4,c40,c41,c42,c43,c44,form] at sz
  lia

def Holds21 (L : List (Box 4)) := Modular L ∧ L.length=21

theorem order21 (goal : P4 → Prop)
    (sorted : ∀ L, Holds21 L → ordered (table L) = true → goal (table L))
    (sw0 : ∀ x, goal (swap0 x) → goal x)
    (sw1 : ∀ x, goal (swap1 x) → goal x)
    (sw2 : ∀ x, goal (swap2 x) → goal x) :
    ∀ L, Holds21 L → goal (table L) := by
  intro L
  suffices ∀ n : Nat, ∀ A, potential (table A) = n → Holds21 A → goal (table A) from
    this _ L rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A eq h
    by_cases h0 : potential (table A) ≤ potential (swap0 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := realize0 h.1
      apply sw0
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    by_cases h1 : potential (table A) ≤ potential (swap1 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := realize1 h.1
      apply sw1
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    by_cases h2 : potential (table A) ≤ potential (swap2 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := realize2 h.1
      apply sw2
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    exact sorted A h (sorted21 _ ((mass_table A).trans h.2) h0 h1 h2)


end Ternary.Mallow
