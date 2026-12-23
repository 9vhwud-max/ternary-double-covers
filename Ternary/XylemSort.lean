import Ternary.XylemLow

/-! A canonical labelling with three adjacent transpositions.
It suffices to minimize an integer potential; no uniqueness is needed. -/
namespace Ternary.Xylem
open Lower Chart Support Wren
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

def normal (i j k l p q r s t u : Nat) :=
  decide (i ≤ j ∧ j ≤ k ∧ k ≤ l ∧
    (i = j → (q < s ∨ (q=s ∧ r≤t))) ∧
    (j = k → (p < q ∨ (p=q ∧ t≤u))) ∧
    (k = l → (q < r ∨ (q=r ∧ s≤t))))

def ordered (B : P4) :=
  normal B.1.1.1.2 B.1.1.2.1 B.1.2.1.1 B.2.1.1.1 B.1.1.2.2 B.1.2.1.2 B.2.1.1.2 B.1.2.2.1 B.2.1.2.1 B.2.2.1.1

def potential : P4 → Nat
  | ((((_,i),(j,p)),((k,q),(s,_))),(((_,r),(t,_)),((_,_),(_,_)))) =>
    5000*(3*i+2*j+k) + 200*p + 100*q + 3*r + 2*s + t

def swap0 (B : P4) : P4 :=
  ((((B.1.1.1.1,B.1.1.2.1),(B.1.1.1.2,B.1.1.2.2)),
   ((B.1.2.1.1,B.1.2.2.1),(B.1.2.1.2,B.1.2.2.2))),
   (((B.2.1.1.1,B.2.1.2.1),(B.2.1.1.2,B.2.1.2.2)),
   ((B.2.2.1.1,B.2.2.2.1),(B.2.2.1.2,B.2.2.2.2))))

private def turn0 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.2.1,B.1,B.2.2.1,B.2.2.2.1,())

theorem actual0 {L : List (Box 4)} (h : Double L) :
    ∃ A : List (Box 4), Double A ∧ A.length=L.length ∧ table A = swap0 (table L) := by
  have he (b : Box 4) (x : Point 4) : hit (turn0 b) x = hit b (turn0 x) := by
    simp [hit,turn0]; ac_rfl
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
    unfold tally
    rw [List.map_map]
    refine Eq.trans ?_ (h (turn0 x))
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => he b x))
  · simp only [table,swap0, Prod.mk.injEq]
    repeat' first | exact hf _ | constructor

def swap1 (B : P4) : P4 :=
  ((((B.1.1.1.1,B.1.1.1.2),(B.1.2.1.1,B.1.2.1.2)),
   ((B.1.1.2.1,B.1.1.2.2),(B.1.2.2.1,B.1.2.2.2))),
   (((B.2.1.1.1,B.2.1.1.2),(B.2.2.1.1,B.2.2.1.2)),
   ((B.2.1.2.1,B.2.1.2.2),(B.2.2.2.1,B.2.2.2.2))))

private def turn1 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.1,B.2.2.1,B.2.1,B.2.2.2.1,())

theorem actual1 {L : List (Box 4)} (h : Double L) :
    ∃ A : List (Box 4), Double A ∧ A.length=L.length ∧ table A = swap1 (table L) := by
  have he (b : Box 4) (x : Point 4) : hit (turn1 b) x = hit b (turn1 x) := by
    simp [hit,turn1]; ac_rfl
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
    unfold tally
    rw [List.map_map]
    refine Eq.trans ?_ (h (turn1 x))
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => he b x))
  · simp only [table,swap1, Prod.mk.injEq]
    repeat' first | exact hf _ | constructor

def swap2 (B : P4) : P4 :=
  ((((B.1.1.1.1,B.1.1.1.2),(B.1.1.2.1,B.1.1.2.2)),
   ((B.2.1.1.1,B.2.1.1.2),(B.2.1.2.1,B.2.1.2.2))),
   (((B.1.2.1.1,B.1.2.1.2),(B.1.2.2.1,B.1.2.2.2)),
   ((B.2.2.1.1,B.2.2.1.2),(B.2.2.2.1,B.2.2.2.2))))

private def turn2 {α : Type} (B : Word α 4) : Word α 4 :=
  (B.1,B.2.1,B.2.2.2.1,B.2.2.1,())

theorem actual2 {L : List (Box 4)} (h : Double L) :
    ∃ A : List (Box 4), Double A ∧ A.length=L.length ∧ table A = swap2 (table L) := by
  have he (b : Box 4) (x : Point 4) : hit (turn2 b) x = hit b (turn2 x) := by
    simp [hit,turn2]; ac_rfl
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
    unfold tally
    rw [List.map_map]
    refine Eq.trans ?_ (h (turn2 x))
    exact congrArg List.sum (congrArg (fun f => L.map f) (funext fun b => he b x))
  · simp only [table,swap2, Prod.mk.injEq]
    repeat' first | exact hf _ | constructor

theorem form_exists (B : P4) : ∃ a i j k l p q r s t u v w x y z : Nat, B = form a i j k l p q r s t u v w x y z :=
  ⟨B.1.1.1.1,B.1.1.1.2,B.1.1.2.1,B.1.2.1.1,B.2.1.1.1,B.1.1.2.2,B.1.2.1.2,B.2.1.1.2,B.1.2.2.1,B.2.1.2.1,B.2.2.1.1,B.2.2.2.1,B.2.2.1.2,B.2.1.2.2,B.1.2.2.2,B.2.2.2.2,rfl⟩

theorem normalized (B : P4) (sz : mass4 B = 22)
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

def Admits (L : List (Box 4)) := Double L ∧ L.length=22

theorem by_order (goal : P4 → Prop)
    (sorted : ∀ L, Admits L → ordered (table L) = true → goal (table L))
    (sw0 : ∀ x, goal (swap0 x) → goal x)
    (sw1 : ∀ x, goal (swap1 x) → goal x)
    (sw2 : ∀ x, goal (swap2 x) → goal x) :
    ∀ L, Admits L → goal (table L) := by
  intro L
  suffices ∀ n : Nat, ∀ A, potential (table A) = n → Admits A → goal (table A) from
    this _ L rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro A eq h
    by_cases h0 : potential (table A) ≤ potential (swap0 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := actual0 h.1
      apply sw0
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    by_cases h1 : potential (table A) ≤ potential (swap1 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := actual1 h.1
      apply sw1
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    by_cases h2 : potential (table A) ≤ potential (swap2 (table A))
    case neg =>
      obtain ⟨B,c,m,q⟩ := actual2 h.1
      apply sw2
      rw [← q]
      exact ih _ (by rw [q,← eq]; omega) B rfl ⟨c,m.trans h.2⟩
    exact sorted A h (normalized _ ((mass_table A).trans h.2) h0 h1 h2)

end Ternary.Xylem
