import Ternary.CedarUniform

/-! Exact branch and bound on a common third layer. One-coordinate steps enumerate all remaining slack. -/
namespace Ternary.Cedar
open Lower Chart Joint Zinc Birch Support Xylem Wren
set_option maxHeartbeats 4400000
set_option maxRecDepth 4096

def next10 : Edges → List Edges
  | (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9) =>
    [(t0+1,t1,t2,t3,t4,t5,t6,t7,t8,t9),
     (t0,t1+1,t2,t3,t4,t5,t6,t7,t8,t9),
     (t0,t1,t2+1,t3,t4,t5,t6,t7,t8,t9),
     (t0,t1,t2,t3+1,t4,t5,t6,t7,t8,t9),
     (t0,t1,t2,t3,t4+1,t5,t6,t7,t8,t9),
     (t0,t1,t2,t3,t4,t5+1,t6,t7,t8,t9),
     (t0,t1,t2,t3,t4,t5,t6+1,t7,t8,t9),
     (t0,t1,t2,t3,t4,t5,t6,t7+1,t8,t9),
     (t0,t1,t2,t3,t4,t5,t6,t7,t8+1,t9),
     (t0,t1,t2,t3,t4,t5,t6,t7,t8,t9+1)]

theorem step10 {a b} (h : Under a b) (v : weight10 a < weight10 b) :
    ∃ c ∈ next10 a, Under c b ∧ weight10 c = weight10 a + 1 := by
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9⟩ := a
  simp only [Under,weight10] at h v
  have g : t0 < b.1 ∨
      t1 < b.2.1 ∨
      t2 < b.2.2.1 ∨
      t3 < b.2.2.2.1 ∨
      t4 < b.2.2.2.2.1 ∨
      t5 < b.2.2.2.2.2.1 ∨
      t6 < b.2.2.2.2.2.2.1 ∨
      t7 < b.2.2.2.2.2.2.2.1 ∨
      t8 < b.2.2.2.2.2.2.2.2.1 ∨
      t9 < b.2.2.2.2.2.2.2.2.2 := by omega
  rcases g with g|g|g|g|g|g|g|g|g|g
  · refine ⟨(t0+1,t1,t2,t3,t4,t5,t6,t7,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1+1,t2,t3,t4,t5,t6,t7,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2+1,t3,t4,t5,t6,t7,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2,t3+1,t4,t5,t6,t7,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2,t3,t4+1,t5,t6,t7,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2,t3,t4,t5+1,t6,t7,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2,t3,t4,t5,t6+1,t7,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2,t3,t4,t5,t6,t7+1,t8,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2,t3,t4,t5,t6,t7,t8+1,t9),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega
  · refine ⟨(t0,t1,t2,t3,t4,t5,t6,t7,t8,t9+1),?_,?_⟩
    · simp [next10]
    · simp only [Under,weight10]; omega

theorem same10 {a b} (h : Under a b) (v : weight10 a = weight10 b) : a = b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_⟩ := b
  simp only [Under,weight10,Prod.mk.injEq] at *
  omega

def last8 (t : Edges) :=
  let u := fixed8 t
  survey false u && fast (project u 4)

theorem last8_ok {t} (a : Actual (fixed8 t)) : last8 t = true := by
  simp only [last8,survey_ok a,Bool.true_and,fast,Bool.or_eq_true,decide_eq_true_eq]
  by_cases g : 68 ≤ widthOf (project (fixed8 t) 4)
  · exact .inl g
  unfold widthOf at g
  exact .inr (quick_ok (a.face 4) (by omega))

def finish8 : Nat → Edges → Bool
  | 0, t => last8 t
  | n+1, t => (next10 t).any fun q => limits q && finish8 n q

theorem finish_ok {t} (k : limits t = true) (v : last8 t = true) (n : Nat)
    {a} (s : weight10 a + n = weight10 t) (g : Under a t) :
    finish8 n a = true := by
  induction n generalizing a with
  | zero =>
    have := same10 g (by omega)
    subst a; exact v
  | succ n ih =>
    obtain ⟨b,j,h,e⟩ := step10 g (by omega)
    exact List.any_eq_true.mpr ⟨b,j,by rw [Bool.and_eq_true]; exact ⟨limits_under h k,ih (by omega) h⟩⟩

def walk : List (Fin 5) → Edges → Bool
  | [], a => finish8 (14-weight10 a) a
  | i::is, a => (minima i).any fun d =>
    let b := meetCost a (extend i d)
    limits b && walk is b

theorem walk_ok {t} (w : weight10 t = 14) (k : limits t = true) (g : coverCosts t)
    (v : last8 t = true) (l : List (Fin 5)) {a} (h : Under a t) : walk l a = true := by
  induction l generalizing a with
  | nil =>
    have e : weight10 a ≤ 14 := by
      have e := limits_under h k
      simp only [limits,Bool.and_eq_true,decide_eq_true_eq] at e
      exact e.1.1.1.1.1
    exact finish_ok k v _ (by omega) h
  | cons i l ih =>
    obtain ⟨d,j,hd⟩ := g i
    have u := join_under h hd
    exact List.any_eq_true.mpr ⟨d,j,by rw [Bool.and_eq_true]; exact ⟨limits_under u k,ih u⟩⟩

end Ternary.Cedar
