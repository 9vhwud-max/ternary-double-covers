import Ternary.OffsetTripleShape
/-! Two aligned pure triangles in each direction force a fold:
at the third column, the first two rows have identical carriers.
Only the opposite corner needs a mass upper bound. -/
namespace Ternary.Active.Refine.Foot.Offset
open Lower Chart SupportCode Corner
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {g : Corner.Grid i j}
  {x y z a b c : Fin 3} {B : Box d}

def together (u v : Window d) (B : Box d) :=
  if oddHit u B = 1 ∧ oddHit v B = 1 then 1 else 0

private theorem bit (x : Window d) (B : Box d) : oddHit x B ≤ 1 := by unfold oddHit; omega

theorem through {u : Window d} (p : pure L i (put u i none)) (t : Triple x y z) (m : B ∈ L) :
    (oddHit (put u i (some x)) B + oddHit (put u i (some y)) B +
     oddHit (put u i (some z)) B) % 2 = 0 := by
  have e := odd_parity u B i
  rw [allAt,reorder t,absent m p.1.2.1] at e; omega

theorem joined {u : Window d} (p : pure L i (put u i none)) (t : Triple x y z) :
    total L (together (put u i (some x)) (put u i (some y))) = 1 := by
  have eq (B) (m : B ∈ L) :
      oddHit (put u i (some x)) B + oddHit (put u i (some y)) B =
      oddHit (put u i (some z)) B + 2*together (put u i (some x)) (put u i (some y)) B := by
    have := through p t m
    have := bit (put u i (some x)) B
    have := bit (put u i (some y)) B
    have := bit (put u i (some z)) B
    unfold together; split <;> omega
  have u1 := total_le L _ _ (fun B m => Nat.le_of_eq (eq B m))
  have u2 := total_le L _ _ (fun B m => Nat.le_of_eq (eq B m).symm)
  have e := Nat.le_antisymm u1 u2
  have q (v) : count L (put u i (some v)) = 2 := by simpa only [put_twice] using pos_of_pure p v
  rw [total_plus,total_plus,total_scale] at e
  unfold count at q
  rw [q,q,q] at e; omega

private theorem equal_sum {f k : Box d → Nat} (h : ∀ B ∈ L, f B ≤ k B)
    (e : total L f = total L k) (m : B ∈ L) : f B = k B := by
  induction L with
  | nil => contradiction
  | cons b L ih =>
    have ht (Y) (y : Y ∈ L) := h Y (List.mem_cons_of_mem _ y)
    have := total_le L _ _ ht
    have := h b (by simp)
    rw [total_cons,total_cons] at e
    rcases List.mem_cons.mp m with rfl | m
    · omega
    exact ih ht (by omega) m

theorem no_square (t : Triple x y z) (s : Triple a b c)
    (u : pure L i (g.cell none (some a))) (v : pure L i (g.cell none (some b)))
    (p : pure L j (g.cell (some x) none)) (q : pure L j (g.cell (some y) none))
    (light : count L (g.cell (some z) (some c)) ≤ 2) (m : B ∈ L)
    (xa : oddHit (g.cell (some x) (some a)) B = 1)
    (ya : oddHit (g.cell (some y) (some a)) B = 1)
    (xb : oddHit (g.cell (some x) (some b)) B = 1) : False := by
  have yb := (paired_cols (g:=g) xa ya (some b)).symm.trans xb
  have f : full g x y a b B = 1 := by
    change (if together (g.cell (some x) (some a)) (g.cell (some y) (some a)) B = 1 ∧
      together (g.cell (some x) (some b)) (g.cell (some y) (some b)) B = 1 then 1 else 0) = 1
    simp [together,xa,ya,xb,yb]
  have e := (Corner.square (g:=g) t s u v p q).1
  obtain ⟨l,r,eq⟩ := List.append_of_mem m
  rw [eq] at e light
  simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons,f] at e
  omega

private theorem fold_arm (t : Triple x y z) (s : Triple a b c)
    (u : pure L i (g.cell none (some a))) (v : pure L i (g.cell none (some b)))
    (p : pure L j (g.cell (some x) none)) (q : pure L j (g.cell (some y) none))
    (light : count L (g.cell (some z) (some c)) ≤ 2) (m : B ∈ L)
    (xa : oddHit (g.cell (some x) (some a)) B = 1)
    (za : oddHit (g.cell (some z) (some a)) B = 1) :
    oddHit (g.cell (some z) (some b)) B = 1 := by
  have parity (A) (k : A ∈ L) := through (u:=g.cell none (some a)) (i:=i)
    (by rw [g.row]; exact u) t k
  have left := joined (u:=g.cell (some x) none) (i:=j) (by rw [g.col]; exact p) s
  have right := joined (u:=g.cell none (some a)) (i:=i)
    (by rw [g.row]; exact u) (show Triple x z y from ⟨t.2.1,t.1,Ne.symm t.2.2⟩)
  simp only [g.col] at left
  simp only [g.row] at right parity
  have weak (A) (k : A ∈ L) :
      together (g.cell (some x) (some a)) (g.cell (some x) (some b)) A ≤
        together (g.cell (some x) (some a)) (g.cell (some z) (some a)) A := by
    unfold together; split
    · rename_i e
      have ny : oddHit (g.cell (some y) (some a)) A ≠ 1 :=
        fun h => no_square (g:=g) t s u v p q light k e.1 h e.2
      have := bit (g.cell (some y) (some a)) A
      have := bit (g.cell (some z) (some a)) A
      have := parity A k
      split <;> omega
    exact Nat.zero_le _
  have eq := equal_sum weak (left.trans right.symm) m
  rw [←paired_cols (g:=g) xa za]
  unfold together at eq; split at eq <;> split at eq <;> omega

theorem fold_side (t : Triple x y z) (s : Triple a b c)
    (u : pure L i (g.cell none (some a))) (v : pure L i (g.cell none (some b)))
    (p : pure L j (g.cell (some x) none)) (q : pure L j (g.cell (some y) none))
    (light : count L (g.cell (some z) (some c)) ≤ 2) (m : B ∈ L)
    (za : oddHit (g.cell (some z) (some a)) B = 1) :
    oddHit (g.cell (some z) (some b)) B = 1 := by
  have par := through (u:=g.cell none (some a)) (i:=i) (by rw [g.row]; exact u) t m
  simp only [g.row] at par
  have := bit (g.cell (some x) (some a)) B
  have := bit (g.cell (some y) (some a)) B
  by_cases h : oddHit (g.cell (some x) (some a)) B = 1
  · exact fold_arm (g:=g) t s u v p q light m h za
  exact fold_arm (g:=g) (show Triple y x z from ⟨Ne.symm t.1,t.2.2,t.2.1⟩) s
    u v q p light m (by omega) za

end Ternary.Active.Refine.Foot.Offset
