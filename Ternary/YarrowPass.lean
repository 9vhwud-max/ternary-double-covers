import Ternary.YarrowGate

/-! A test on the actual eighteen children, not just the global
inequalities on their averaged rank profiles. -/
namespace Ternary.Yarrow
open Lower Chart Joint Xylem
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

variable {d : Nat}

private theorem sumI_constant (n k : Nat) :
    sumI (fun _ : Fin n => k) = n*k := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]

private theorem sumI_singles (b : Box d) :
    sumI (fun i => 1-isPair (axis b i)) = d-pairs b := by
  have he : (fun i => 1-isPair (axis b i)+isPair (axis b i)) =
      fun _ : Fin d => 1 := by
    funext i
    cases axis b i <;> rfl
  have hc := congrArg sumI he
  rw [sumI_add,sumI_pairs,sumI_constant,Nat.mul_one] at hc
  omega

theorem sections (g : Nat → Nat) (L : List (Box (d+1))) :
    sumI (fun i => sum3 (fun v =>
        total (restrictList L i v) (fun b => g (pairs b)))) =
      total L (fun b => (d+1-pairs b)*g (pairs b)+2*pairs b*g (pairs b-1)) := by
  simp only [sum3,restrict_total,← total_plus,← Nat.add_mul,side_mass,sumI_swap]
  apply congrArg (total L)
  funext b
  have he : (fun i => (1 + isPair (axis b i)) * g (pairs (shrink b i))) =
      fun i => g (pairs b)*(1-isPair (axis b i)) + (2*g (pairs b-1))*isPair (axis b i) := by
    funext i
    rw [pairs_shrink b i]
    cases axis b i <;> simp [isPair]
  rw [he,sumI_add,sumI_mul,sumI_mul,sumI_singles,sumI_pairs]
  ac_rfl

def Poor (A : List (Box 5)) := Seven A.length (C A 0) (C A 1) (C A 2) (C A 3)

theorem degree6 {L : List (Box 6)} (h : Double L) :
    738 ≤ 6*C L 0+7*C L 1+8*C L 2+9*C L 3+10*C L 4+11*C L 5+12*C L 6 := by
  have lo (A : List (Box 5)) (a : Double A) : 41 ≤ total A (fun _ => 1) := by
    rw [total_const,Nat.one_mul]
    exact five_exact.2 A a
  have u := lift_cost (fun _ => 1) 41 lo L h
  rw [sum6 L (fun k => (6-k)*1+2*k*1)] at u
  exact u

theorem bill6 {L : List (Box 6)} (h : Double L)
    (ok : ∀ i v, ¬Poor (restrictList L i v)) :
    119196 ≤ 1854*C L 0+1868*C L 1+1784*C L 2+1632*C L 3+
      1472*C L 4+1408*C L 5+1536*C L 6 := by
  have lo (i : Fin 6) (v : Fin 3) :
      6622 ≤ total (restrictList L i v) (fun b => fee5 (pairs b)) := by
    apply Nat.le_of_not_gt
    intro u
    exact ok i v (seven (restrict_double h i v) u)
  have v := sumI_mono (fun i => Nat.add_le_add (Nat.add_le_add (lo i 0) (lo i 1)) (lo i 2))
  rw [sumI_constant] at v
  change 119196 ≤ sumI (fun i => sum3 (fun j =>
      total (restrictList L i j) (fun b => fee5 (pairs b)))) at v
  rw [sections, sum6 L (fun k => (6-k)*fee5 k+2*k*fee5 (k-1))] at v
  exact v

theorem compressed {L : List (Box 6)} (h : Double L) (len : L.length = 76)
    (ok : ∀ i v, ¬Poor (restrictList L i v)) :
    231*C L 0+102*C L 1+28*C L 2 ≤ 606 := by
  have p := degree6 h
  have q := bill6 h ok
  have g := vol6 h
  have r := size6 L
  lia

theorem sparse6 {L : List (Box 6)} (h : Double L) :
    614 ≤ 231*C L 0+102*C L 1+28*C L 2 := by
  have ⟨a,b⟩ := layers6 h
  have vol := vol6 h
  obtain ⟨u,v,w⟩ := sparse h (by decide)
  have z : C L 0 = 0 ∨ C L 0 = 2 ∨ 4 ≤ C L 0 := by omega
  rcases z with z|z|z
  · have d : C L 1 = 3 ∨ C L 1 = 5 ∨ C L 1 = 7 ∨ 9 ≤ C L 1 := by omega
    rcases d with d|d|d|d
    · have := u z d; omega
    · have := v z d; omega
    · have := w z d; omega
    · omega
  · omega
  · omega

/-- At exactly 76, at least one actual section is a five-dimensional
minimum with one of the seven specified prefixes. -/
theorem necessary {L : List (Box 6)} (h : Double L) (len : L.length = 76) :
    ∃ i v, Poor (restrictList L i v) := by
  apply Classical.byContradiction
  intro e
  have t := compressed h len (fun i v g => e ⟨i,v,g⟩)
  have u := sparse6 h
  omega

theorem six_if (no : ∀ A : List (Box 5), Double A → ¬Poor A)
    {L : List (Box 6)} (h : Double L) : 77 ≤ L.length := by
  have b := six_verified h
  apply Nat.le_of_not_gt
  intro lt
  obtain ⟨i,v,hu⟩ := necessary h (by omega)
  exact no _ (restrict_double h i v) hu

end Ternary.Yarrow
