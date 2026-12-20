import Ternary.BlockPrices

/-! Any number of five-axis parts may be present. We do not require
the individual odd fields to be functions of a single part. -/
namespace Ternary.Active.Refine.Cascade.Block
open Lower Chart Outer
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n}

theorem volumes (L : List (Box d)) (c : Fin d → Fin n) (k : Fin n) :
    V L c idle + V L c (solo k) = V L c (other k) ∧
    N L c idle + N L c (solo k) = N L c (other k) ∧
    V L c (other k) + V L c (residual k) + V L c manyOn = 4^d ∧
    N L c (other k) + N L c (residual k) + N L c manyOn = 2^d * L.length := by
  have e (x) := (states L c x k).1
  have f (x) := (states L c x k).2.2
  unfold V N subtotal
  constructor
  · rw [←census_add,funext e]
  constructor
  · rw [←census_add]; simp only [←Nat.add_mul,e]
  constructor
  · rw [←census_add,←census_add,funext f,census_const,Nat.one_mul]
  rw [←census_add,←census_add]
  simp only [←Nat.add_mul,f,Nat.one_mul,census_count]

private theorem color_path (sp : Split L c) {i j} (e : Path L i j) : c i = c j := by
  induction e with
  | nil => rfl
  | step _ a ih => exact ih.trans (sp _ _ a)

def Allowed (L : List (Box d)) (c : Fin d → Fin n) :=
  ∀ k, size (rest c k) = 5 ∨ Width L (piece c k) 4

theorem five_of (sp : Split L c) (a : Allowed L c) : Five L := by
  classical
  intro i
  have e (j) : component L i j = band L (piece c (c i)) i j := by
    by_cases p : c j = c i
    · simp [band,piece,p]
    have b : ¬Path L j i := fun q => p (color_path sp q)
    simp [component,band,b]
  rw [funext e]
  rcases a (c i) with s|t
  · have q := inside_bound (L:=L) s i (by simp [rest])
    have u : (fun j => ¬rest c (c i) j) = piece c (c i) := by
      funext j; simp [rest,piece]
    rw [u] at q; exact q
  exact Nat.le_trans (t i rfl) (by decide)

theorem pivot_bound (cov : Double L) (w : Five L) (loc : LocalBits L c) (sp : Split L c)
    {k : Fin n} (cap : 4*V L c (residual k) ≤ 8*V L c idle + V L c manyOn)
    (sz : size (rest c k) = 5) : 3038 * 2^d ≤ 3025 * L.length := by
  obtain ⟨v,_,p,q⟩ := volumes L c k
  have r := residual_price cov w loc k
  have m := together_price cov w loc sp
  have b := main_price cov loc sz
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d)]
  omega

/-- A family of arbitrary length. The second alternative allows all
components of order at most four to be grouped into one residual part. -/
theorem separated (cov : Double L) (pos : 0 < n)
    (sp : Split L c) (loc : LocalBits L c) (a : Allowed L c) : 2^d ≤ L.length := by
  have w := five_of sp a
  obtain ⟨k,cap⟩ := pivotal loc pos
  rcases a k with sz|small
  · have := pivot_bound cov w loc sp cap sz
    omega
  obtain ⟨v,b,p,q⟩ := volumes L c k
  have r := residual_price cov w loc k
  have m := together_price cov w loc sp
  have s := small_price cov loc small
  have i := idle_price cov c
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  omega

theorem all_fives (cov : Double L) (pos : 0 < n)
    (sp : Split L c) (loc : LocalBits L c) (sz : ∀ k, size (rest c k) = 5) :
    3038 * 2^d ≤ 3025 * L.length := by
  obtain ⟨k,cap⟩ := pivotal loc pos
  exact pivot_bound cov (five_of sp (fun j => .inl (sz j))) loc sp cap (sz k)

/-- Stronger but sometimes easier to check: the individual fields are local. -/
def LocalFields (L : List (Box d)) (c : Fin d → Fin n) :=
  ∀ i j, c i ≠ c j → ∀ x u, field L j (put x i u) % 2 = field L j x % 2

theorem of_fields (e : LocalFields L c) : Split L c ∧ LocalBits L c := by
  constructor
  · rintro i j ⟨x,u,_,z⟩
    exact Classical.byContradiction fun a => z (e _ _ a x u)
  intro k i a x u
  have r : sig L c (put x i u) k = 1 ↔ sig L c x k = 1 := by
    rw [sig_off,sig_off]
    constructor
    · rintro ⟨j,b,o⟩; exact ⟨j,b,(e i j (fun h => a (h.trans b)) x u).symm.trans o⟩
    rintro ⟨j,b,o⟩; exact ⟨j,b,(e i j (fun h => a (h.trans b)) x u).trans o⟩
  have := sig_le L c (put x i u) k
  have := sig_le L c x k
  omega

theorem independent_blocks (cov : Double L) (pos : 0 < n)
    (e : LocalFields L c) (a : Allowed L c) : 2^d ≤ L.length :=
  separated cov pos (of_fields e).1 (of_fields e).2 a

/-- Only single-part activity needs the modular estimate; a group
may contain several components. -/
theorem seven_price (cov : Double L) (loc : LocalBits L c) {k : Fin n}
    (sz : size (rest c k) ≤ 7) :
    133 * V L c (other k) ≤ 128 * N L c (other k) := by
  have a (x) : other k (sig L c x) = Y L (rest c k) x := away_off L c x k
  unfold V N
  rw [funext a]
  apply seven_cost cov sz
  intro i b x u
  have t : c i=k := Classical.byContradiction b
  have y : Y L (rest c k) (put x i u) = Y L (rest c k) x := by
    rw [←a,←a]; unfold other; rw [away_move loc k i t]
  have := outside_odd (L:=L) (A:=rest c k) (put x i u)
  have := outside_odd (L:=L) (A:=rest c k) x
  omega

theorem solo_price (cov : Double L) (w : Five L) (loc : LocalBits L c) (k : Fin n) :
    10 * V L c (solo k) ≤ 11 * N L c (solo k) := by
  apply Outer.local_five cov (width w (fun _ => True))
  · intro x _ z
    obtain ⟨j,_,p⟩ := starred cov z
    exact ⟨j,trivial,p⟩
  · intro i x p u; simp only [sig_move loc p.1.2.1 u]

theorem flexible (cov : Double L) (pos : 0 < n) (w : Five L)
    (sp : Split L c) (loc : LocalBits L c)
    (a : ∀ k, size (rest c k) ≤ 7 ∨ Width L (piece c k) 4 ∨
      V L c (solo k) ≤ 9 * V L c idle) : 2^d ≤ L.length := by
  obtain ⟨k,cap⟩ := pivotal loc pos
  obtain ⟨v,b,p,q⟩ := volumes L c k
  have r := residual_price cov w loc k
  have m := together_price cov w loc sp
  have i := idle_price cov c
  have t := solo_price cov w loc k
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]
  rcases a k with sz|small|rare
  · have := seven_price cov loc sz; omega
  · have := small_price cov loc small; omega
  omega

theorem seven_parts (cov : Double L) (pos : 0 < n) (w : Five L)
    (sp : Split L c) (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7) :
    3038 * 2^d ≤ 3025 * L.length := by
  obtain ⟨k,cap⟩ := pivotal loc pos
  obtain ⟨v,b,p,q⟩ := volumes L c k
  have r := residual_price cov w loc k
  have m := together_price cov w loc sp
  have i := idle_price cov c
  have t := solo_price cov w loc k
  have f := seven_price cov loc (sz k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,Nat.mul_left_comm (2^d)]
  omega

end Ternary.Active.Refine.Cascade.Block
