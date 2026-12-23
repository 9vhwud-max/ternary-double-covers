import Ternary.WrenLocks

/-! A low-rank screen using all three cuts of the same array. -/
namespace Ternary.Wren
open Lower Chart Joint
set_option maxHeartbeats 2600000

variable {L : List (Box 3)} {i j k : Fin 3}

def Frame (i j k : Fin 3) := i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem sum_frame (fr : Frame i j k) (f : Fin 3 → Nat) :
    sumI f = f i + f j + f k := by
  have split : f = fun t => (f i * (if t = i then 1 else 0) +
      f j * (if t = j then 1 else 0)) + f k * (if t = k then 1 else 0) := by
    funext t
    unfold Frame at fr
    have h : t=i ∨ t=j ∨ t=k := by omega
    rcases fr with ⟨a,b,c⟩
    rcases h with rfl|rfl|rfl <;> simp [a,b,c,Ne.symm a,Ne.symm b,Ne.symm c]
  have e := congrArg sumI split
  simpa only [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] using e

theorem two_columns (L : List (Box 3)) (fr : Frame i j k) (v : Fin 3) :
    Y L i j v + Y L i k v = C (restrictList L i v) 1 := by
  rw [← sumY, sum_frame fr, diag, Nat.zero_add]

private theorem need_edge (h : Double L) (fr : Frame i j k)
    (a : C L 0 = 0) (b : Xi L i = 0) (short : Xi L k + 2*Xij L i k < 9) :
    arrow L i j := by
  apply Classical.byContradiction
  intro no
  have large (v : Fin 3) : 3 ≤ Y L i k v := by
    have hv : Y L i j v % 2 ≠ 1 := fun e => no ⟨v,e⟩
    have hp := odd_row h a i b v
    rw [sum_frame fr,diag] at hp
    have := Y_ne_one h a i b k v
    omega
  have := large 0
  have := large 1
  have := large 2
  have hs := Y_sum L i k fr.2.1
  unfold sum3 at hs
  omega

private theorem isolated (h : Double L) (fr : Frame i j k)
    (six : C L 0 + 2*Xi L i = 6) (c : Xi L j = 0) (e : Xi L k = 0) :
    Xij L i j + Xij L i k ≠ 1 := by
  intro one
  have hz := six_points h i six (fun v => by
    rw [← two_columns L fr]
    have := Y_cap L i j fr.1 v
    have := Y_cap L i k fr.2.1 v
    omega)
  have van (v) := (two_columns L fr v).trans (hz v)
  have := van 0
  have := van 1
  have := van 2
  have hj := Y_sum L i j fr.1
  have hk := Y_sum L i k fr.2.1
  unfold sum3 at hj hk
  omega

private theorem trio (h : Double L) (a : C L 0 = 0) (c : Xi L j = 3)
    (v : Fin 3) : C (restrictList L j v) 0 = 2 := by
  have hs := empty_faces L j
  simp only [sum3] at hs
  have le (w : Fin 3) : C (restrictList L j w) 0 ≤ 2 := by
    have := one_cut L j w
    have := empty_even (restrict_double h j w)
    omega
  have := le 0
  have := le 1
  have := le 2
  have e : v=0 ∨ v=1 ∨ v=2 := by omega
  rcases e with rfl|rfl|rfl <;> omega

/-- This rules out a candidate which passes the three independent
section tests.  The side seen on one cut has to be the same side
when it is observed from the transverse cut. -/
theorem cross_exclusion (h : Double L) (fr : Frame i j k)
    (a : C L 0 = 0) (b : Xi L i ≤ 2) (c : Xi L j = 3) (e : Xi L k = 0)
    (r : Xij L i j = 0) (s : Xij L i k ≤ 2) : Xij L j k ≠ 1 := by
  intro one
  have other (l) (h1 : l ≠ i) (h2 : l ≠ j) : Xi L l + Xij L i l ≤ 2 := by
    rw [show l=k by unfold Frame at fr; omega, e, Nat.zero_add]
    exact s
  obtain ⟨u,_,lock⟩ := forced_lock h a fr.1 b (by omega) other
  have back := one_forces_two h a fr.1 u lock
  have jf : Frame j i k := ⟨Ne.symm fr.1,fr.2.2,fr.2.1⟩
  have hz (v) : Y L j k v = 0 := by
    have hp := low_parity (restrict_double h j v)
    rw [trio h a c v, ← two_columns L jf] at hp
    have hi := Y_cap L j i jf.1 v
    rw [Xij_symm L j i] at hi
    have := Y_cap L j k jf.2.1 v
    have := back v
    omega
  have hs := Y_sum L j k fr.2.2
  simp [sum3,hz,one] at hs

/-- The seven entries are ordered by the masks 0,i,j,ij,k,ik,jk. -/
def test (a b c d e f g : Nat) := decide (
  ¬ (a=0 ∧ b=1) ∧
  6 ≤ a + 2*b + 2*(room a b c d + room a b e f) ∧
  ¬ (a ≤ 2 ∧ b=0 ∧ c=0 ∧ d=1) ∧
  ¬ (a + 2*b = 6 ∧ c=0 ∧ e=0 ∧ d+f=1) ∧
  ¬ (a=0 ∧ b=0 ∧ c=0 ∧ e+2*f < 9 ∧ e+2*g < 9 ∧ d<4) ∧
  ¬ (a=0 ∧ b≤2 ∧ c=3 ∧ e=0 ∧ d=0 ∧ f≤2 ∧ g=1))

theorem test_ok (h : Double L) (fr : Frame i j k) :
    test (C L 0) (Xi L i) (Xi L j) (Xij L i j) (Xi L k) (Xij L i k) (Xij L j k) = true := by
  unfold test
  apply decide_eq_true
  refine ⟨fun ⟨a,b⟩ => Xi_no_one h a i b, ?_,
    fun ⟨a,b,c,d⟩ => no_lone_pair h a fr.1 b c d,
    fun ⟨w,x,y,z⟩ => isolated h fr w x y z, ?_,
    fun ⟨a,b,c,e,r,s,w⟩ => cross_exclusion h fr a b c e r s w⟩
  · have hh := row_price h i
    rw [sum_frame fr] at hh
    simpa only [tariff, ite_true, fr.1, fr.2.1, ite_false, Nat.zero_add] using hh
  · rintro ⟨a,b,c,t,u,r⟩
    have jf : Frame j i k := ⟨Ne.symm fr.1,fr.2.2,fr.2.1⟩
    exact Nat.not_le_of_lt r (both_cost h a fr.1 b c (need_edge h fr a b t) (need_edge h jf a c u))

end Ternary.Wren
