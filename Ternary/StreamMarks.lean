import Ternary.OffsetTripleLine
import Ternary.AdaptTickets

/-! A pair-side payment on every odd line, not just on first directions.
The price is a number of marks of actual occurrences, not a line degree. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {r n : Nat}

def pairMarks (L : List (Box d)) (i : Fin d) (x : Window d) :=
  total L fun b => isPair (axis b i) * oddHit x b

theorem partition (L : List (Box d)) (i : Fin d) (x : Window d) :
    pairMarks L i x + Foot.Offset.singleMarks L i x = count L x := by
  unfold pairMarks Foot.Offset.singleMarks count
  induction L with
  | nil => rfl
  | cons b L ih =>
    simp only [total_cons]
    cases axis b i <;> simp only [isPair] at ih ⊢ <;> omega

theorem supply (cov : Double L) (o : field L i x % 2 = 1) :
    2 ≤ allAt i (pairMarks L i) x ∧
    (count L (put x i none) = 0 → 6 ≤ allAt i (pairMarks L i) x) := by
  have t := Foot.Offset.marks L i x
  have eq : allAt i (pairMarks L i) x + allAt i (Foot.Offset.singleMarks L i) x =
      allAt i (count L) x := by
    have e (v) := partition L i (put x i v)
    have := e none; have := e (some 0); have := e (some 1); have := e (some 2)
    simp only [allAt,sum4,sum3]; omega
  have a := Corner.line_mod cov x i
  rw [o] at a
  have := (on_line cov i x none).2
  have := odd_line_mass cov x i o
  omega

private theorem spread (L : List (Box d)) (x : Window d) (i : Fin d) (u : Cut) :
    2 * pairMarks L i (put x i u) ≤ allAt i (pairMarks L i) x := by
  simp only [pairMarks,allAt,sum4,sum3,←total_plus,←total_scale]
  apply total_le
  intro b _
  have q := Foot.doubled [b] i x u
  simp only [allAt,sum4,sum3,count,total_cons,total_nil,Nat.add_zero] at q
  cases axis b i <;> simp only [isPair,Nat.zero_mul,Nat.one_mul] <;> omega

def paid (L : List (Box d)) (i : Fin d) (x : Window d) :=
  min (if count L (put x i none) = 0 then 2 else 1) (pairMarks L i x)

theorem paid_supply (cov : Double L) (o : field L i x % 2 = 1) :
    2 ≤ allAt i (paid L i) x ∧
    (count L (put x i none) = 0 → 6 ≤ allAt i (paid L i) x) := by
  obtain ⟨t,_⟩ := supply cov o
  constructor
  · have v := spread L x i none
    have a := spread L x i (some 0)
    have b := spread L x i (some 1)
    have c := spread L x i (some 2)
    simp only [allAt,sum4,sum3,paid,put_twice] at t v a b c ⊢
    split <;> omega
  intro z
  have m := Foot.Offset.marks L i x
  rw [z] at m
  have h := odd_unique cov i x o
  have e (u) (j : Foot.Offset.singleMarks L i (put x i u) = 0)
      (k : emptyAt L (put x i u) = 0) : paid L i (put x i u) = 2 := by
    have a := partition L i (put x i u)
    have := (on_line cov i x u).2
    unfold emptyAt at k
    simp only [paid,put_twice,z,↓reduceIte]
    split at k <;> omega
  simp only [allAt,sum4,sum3] at m h ⊢
  rw [show emptyAt L (put x i none) = 1 by simp [emptyAt,z]] at h
  rw [e (some 0) (by omega) (by omega),e (some 1) (by omega) (by omega),
    e (some 2) (by omega) (by omega)]
  omega

def Uses (L : List (Box d)) (r : Nat) (i : Fin d) (x : Window d) :=
  rank L i = r ∧ field L i x % 2 = 1 ∧ ∃ v, count L (put x i v) = 0

noncomputable def bill (L : List (Box d)) (r : Nat) (i : Fin d) (x : Window d) :=
  if Uses L r i x then paid L i x else 0

noncomputable def pressure (L : List (Box d)) (r : Nat) (x : Window d) :=
  sumI (fun i => bill L r i x)

noncomputable def bit (L : List (Box d)) (r : Nat) (x : Window d) (i : Fin d) :=
  if rank L i = r ∧ field L i x % 2 = 1 then 1 else 0

noncomputable def pop (L : List (Box d)) (r : Nat) (x : Window d) :=
  sumI (bit L r x)

def Star (L : List (Box d)) (r : Nat) (x : Window d) :=
  ∃ i, rank L i = r ∧ field L i x % 2 = 1 ∧ axis x i = none

noncomputable def quota (L : List (Box d)) (r : Nat) (x : Window d) :=
  if Star L r x then 3 else min 3 (pop L r x)

theorem quota_le (L : List (Box d)) (r : Nat) (x : Window d) :
    quota L r x ≤ 3 := by unfold quota; split <;> omega

theorem invariant (o : field L i x % 2 = 1) (a : r < rank L i) (v : Cut) :
    quota L r (put x i v) = quota L r x := by
  have eq (j) (e : rank L j = r) :
      field L j (put x i v) % 2 = field L j x % 2 := by
    apply Classical.byContradiction; intro ne
    have := ordered i j (L:=L) ⟨x,v,o,ne⟩
    omega
  have b : bit L r (put x i v) = bit L r x := by
    funext j
    by_cases e : rank L j = r
    · simp [bit,e,eq j e]
    simp [bit,e]
  have same (j) (e : rank L j = r) : axis (put x i v) j = axis x j :=
    axis_put_other _ _ _ _ (fun h => by subst j; omega)
  have iff : Star L r (put x i v) ↔ Star L r x := by
    constructor <;> rintro ⟨j,e,h,q⟩
    · rw [eq j e] at h; rw [same j e] at q; exact ⟨j,e,h,q⟩
    exact ⟨j,e,by rw [eq j e]; exact h,by rw [same j e]; exact q⟩
  simp [quota,pop,b,iff]

theorem uses_move (L : List (Box d)) (r : Nat) (i : Fin d) (x : Window d) (v : Cut) :
    Uses L r i (put x i v) ↔ Uses L r i x := by
  simp only [Uses,field_self,put_twice]

theorem charge (cov : Double L) (x : Window d) (r : Nat) :
    2 * quota L r x * emptyAt L x ≤ sumI (fun i => allAt i (bill L r i) x) := by
  by_cases z : count L x = 0
  · have h (i) (e : rank L i = r) (o : field L i x % 2 = 1) :
        allAt i (bill L r i) x = allAt i (paid L i) x := by
      have p : Uses L r i x := ⟨e,o,axis x i,by rw [put_back,z]⟩
      simp [bill,allAt,sum4,sum3,uses_move,p]
    rw [emptyAt,ite_eq_left z,Nat.mul_one]
    by_cases s : Star L r x
    · rw [quota,ite_eq_left s]
      obtain ⟨i,e,o,y⟩ := s
      apply Nat.le_trans _ (sumI_ge _ i)
      rw [h i e o]
      exact (paid_supply cov o).2 (by rw [←y,put_back,z])
    have row (i) : 2 * bit L r x i ≤ allAt i (bill L r i) x := by
      unfold bit; split
      · rename_i p; rw [h i p.1 p.2]; exact (paid_supply cov p.2).1
      simp
    have b := sumI_mono row
    rw [sumI_mul] at b
    rw [quota,ite_eq_right s,pop]
    omega
  simp [emptyAt,z]

theorem pressure_cap (L : List (Box d)) (r : Nat) (x : Window d) :
    pressure L r x ≤ count L x * pop L r x := by
  unfold pressure pop
  rw [←sumI_mul]
  apply sumI_mono
  intro i
  by_cases p : Uses L r i x
  · have := partition L i x
    simp [bill,p,bit,p.1,p.2.1,paid]; omega
  simp [bill,p]

theorem vanishes (z : count L x = 0) (r : Nat) : pressure L r x = 0 := by
  have h := pressure_cap L r x; rw [z,Nat.zero_mul] at h; omega

end Ternary.Active.Refine.Stream
