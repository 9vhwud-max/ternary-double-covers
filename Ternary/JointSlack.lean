import Ternary.Outside
import Ternary.SevenAxes

/-!
# Joint incidence deficit on each coordinate
Sparse pair supports improve the available eight-dimensional price.
The remaining cheap section types cannot occur together under the
shared rank-one budget of an eleven-edge parent.
-/
namespace Ternary.Joint
open Lower Chart

def score8 (a b c : Nat) := 17*a + 10*b + 4*c

def cheap (a b : Nat) : Prop :=
  (a=0 ∧ (b=3 ∨ b=7 ∨ b=9)) ∨ (a=2 ∧ b=4)

theorem marked_row {L : List (Box 8)} (h : Double L) :
    90 ≤ score8 (C L 0) (C L 1) (C L 2) ∧
    (score8 (C L 0) (C L 1) (C L 2) < 98 → cheap (C L 0) (C L 1)) := by
  have := eight_top h
  have := eight_next h
  obtain ⟨m,hm⟩ := volume_low h
  unfold score8 cheap
  have hc : C L 0 = 0 ∨ C L 0 = 2 ∨ C L 0 = 4 ∨ 6 ≤ C L 0 := by omega
  rcases hc with ha|ha|ha|ha
  · have ⟨h5,h7⟩ := sparse_axes h ha
    have : C L 1 = 3 ∨ C L 1 = 5 ∨ C L 1 = 7 ∨ C L 1 = 9 ∨ 11 ≤ C L 1 := by omega
    rcases this with t|t|t|t|t <;> omega
  · have : C L 1 = 0 ∨ C L 1 = 2 ∨ C L 1 = 4 ∨ C L 1 = 6 ∨ 8 ≤ C L 1 := by omega
    rcases this with t|t|t|t|t <;> omega
  · have : C L 1 = 1 ∨ 3 ≤ C L 1 := by omega
    rcases this with t|t <;> omega
  · omega

theorem cheap_budget {a b p q s t u : Nat}
    (x : cheap a b) (y : cheap p q) (z : cheap s t)
    (tot : a+p+s=2*u) (pa : a≤u) (pp : p≤u) (ps : s≤u)
    (hb : 11 ≤ u + (b+q+t)) : 13 ≤ u + (b+q+t) := by
  rcases x with ⟨xa,xb⟩|⟨xa,xb⟩ <;>
    rcases y with ⟨ya,yb⟩|⟨ya,yb⟩ <;>
    rcases z with ⟨za,zb⟩|⟨za,zb⟩ <;> omega

theorem refined_row {L : List (Box 8)} (h : Double L) :
    C L 0 = 0 ∨ 94+C L 0 ≤ score8 (C L 0) (C L 1) (C L 2) := by
  by_cases ha : C L 0 = 0
  · exact .inl ha
  right
  by_cases he : C L 1 = 4
  · by_cases hn : C L 0 = 2
    · have := two_four h hn he
      unfold score8; omega
    obtain ⟨m,hm⟩ := volume_low h
    unfold score8; omega
  have := marked_row h
  have hz : 98 ≤ score8 (C L 0) (C L 1) (C L 2) := by
    unfold cheap at this
    omega
  unfold score8 at *
  omega

theorem positive_gain {a p s u x y z : Nat}
    (hx : 90 ≤ x) (hy : 90 ≤ y) (hz : 90 ≤ z)
    (h₁ : a=0 ∨ 94+a ≤ x) (h₂ : p=0 ∨ 94+p ≤ y) (h₃ : s=0 ∨ 94+s ≤ z)
    (tot : a+p+s=2*u) (pa : a≤u) (pp : p≤u) (ps : s≤u)
    (hu : u ≠ 0) : 278+2*u ≤ x+y+z := by omega

theorem marked_gain {L : List (Box 9)} (h : Double L)
    (ha : C L 0=0) (hb : 11 ≤ C L 1) (i : Fin 9) :
    322 ≤ 2*Xi L i + 17*sum3 (fun v => C (restrictList L i v) 0) +
      14*sum3 (fun v => C (restrictList L i v) 1) +
      4*sum3 (fun v => C (restrictList L i v) 2) := by
  have rowv (v : Fin 3) := marked_row (restrict_double h i v)
  have hs := together L i (zero 8)
  have hc (v : Fin 3) := cap L i (zero 8) v
  simp only [zero_eq,freq_one,freq_zero,ha,Nat.zero_add,sum3] at hs hc
  have hr := Nat.le_trans hb (rank_one L i)
  rw [sum3] at hr
  have ⟨x,hx⟩ := rowv 0
  have ⟨y,hy⟩ := rowv 1
  have ⟨z,hz⟩ := rowv 2
  simp only [sum3]
  by_cases hu : Xi L i = 0
  · unfold score8 at x y z hx hy hz
    apply Classical.byContradiction
    intro he
    have hg := cheap_budget (hx (by omega)) (hy (by omega)) (hz (by omega))
      hs.symm (hc 0) (hc 1) (hc 2) hr
    omega
  have hf (v : Fin 3) := refined_row (restrict_double h i v)
  have hg := positive_gain x y z (hf 0) (hf 1) (hf 2) hs.symm (hc 0) (hc 1) (hc 2) hu
  unfold score8 at hg
  omega

theorem marked_lift {L : List (Box 9)} (h : Double L) :
    2430 ≤ 153*C L 0 + 114*C L 1 + 68*C L 2 + 24*C L 3 := by
  have ax (i : Fin 9) :
      270 ≤ 17*sum3 (fun v => C (restrictList L i v) 0) +
        10*sum3 (fun v => C (restrictList L i v) 1) +
        4*sum3 (fun v => C (restrictList L i v) 2) := by
    have ht (v : Fin 3) := (marked_row (restrict_double h i v)).1
    have := ht 0
    have := ht 1
    have := ht 2
    simp only [sum3]
    unfold score8 at *
    omega
  have hi := sumI_mono ax
  simp only [sumI_add,sumI_mul,all_axes,Nat.reduceAdd] at hi
  rw [show sumI (fun _ : Fin 9 => 270) = 2430 by decide +kernel] at hi
  omega

theorem marked_nine {L : List (Box 9)} (h : Double L)
    (ha : C L 0=0) (hb : 11 ≤ C L 1) :
    2898 ≤ 148*C L 1 + 84*C L 2 + 24*C L 3 := by
  have hi := sumI_mono (marked_gain h ha hb)
  simp only [sumI_add,sumI_mul,all_axes,sum_Xi,ha,Nat.reduceAdd] at hi
  rw [show sumI (fun _ : Fin 9 => 322) = 2898 by decide +kernel] at hi
  omega

theorem at_least_54 {L : List (Box 9)} (h : Double L)
    (ha : C L 0=0) (hb : C L 1=11) (hc : C L 2=0) : 54 ≤ C L 3 := by
  have := marked_nine h ha (by omega)
  let tail (x : Box 9) := if 4 ≤ pairs x then 2^(pairs x-4) else 0
  have hv := volume h
  have e (x : Box 9) : 2^pairs x = (if pairs x=0 then 1 else 0) +
      2*(if pairs x=1 then 1 else 0) + 4*(if pairs x=2 then 1 else 0) +
      8*(if pairs x=3 then 1 else 0) + 16*tail x := by
    have aux : ∀ k : Fin 10, 2^k.val = (if k.val=0 then 1 else 0) +
        2*(if k.val=1 then 1 else 0) + 4*(if k.val=2 then 1 else 0) +
        8*(if k.val=3 then 1 else 0) + 16*(if 4 ≤ k.val then 2^(k.val-4) else 0) := by
      decide +kernel
    exact aux ⟨pairs x,Nat.lt_succ_of_le (pairs_le x)⟩
  simp only [e,total_plus,total_scale] at hv
  unfold C at *
  omega

/-- A single price hiding the branch on the first two ranks. -/
def sharedPrice (k : Nat) :=
  285*(if k=0 then 1 else 0) + 148*(if k=1 then 1 else 0) +
  230*(if k=2 then 1 else 0) + 24*(if k=3 then 1 else 0)

theorem shared_nine {L : List (Box 9)} (h : Double L) :
    2898 ≤ total L (fun x => sharedPrice (pairs x)) := by
  simp only [sharedPrice,total_plus,total_scale]
  change 2898 ≤ 285*C L 0 + 148*C L 1 + 230*C L 2 + 24*C L 3
  have := marked_lift h
  have := plain_top h
  obtain ⟨m,hm⟩ := volume_low h
  by_cases ha : C L 0=0
  · by_cases hb : 11 ≤ C L 1
    · have := marked_nine h ha hb; omega
    · have he : C L 1 = 9 ∨ C L 1 = 7 ∨ C L 1 ≤ 5 := by omega
      rcases he with h9|h7|h5 <;> omega
  · omega

open Chart.Relax

theorem shared_cost : Step.witness sharedPrice = 2732 := by decide +kernel

theorem shared_limit {a b : Nat} (p : Price 9 (fun k => a*sharedPrice k) b) :
    b ≤ a*2732 := by
  have ht := p.test9
  have he : evalPrice h9 9 sharedPrice = 2^9*D9*2732 := by decide +kernel
  have mul : evalPrice h9 9 (fun k => a*sharedPrice k) = a * evalPrice h9 9 sharedPrice := by
    unfold evalPrice
    rw [← scale]
    apply agree
    intro k r _
    dsimp only
    ac_rfl
  rw [mul,he] at ht
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^9*D9 by decide)
  exact Nat.le_trans ht (Nat.le_of_eq (by ac_rfl))

theorem shared_separation :
    (∀ A : List (Box 9), Double A → 2898 ≤ total A (fun x => sharedPrice (pairs x))) ∧
    ¬ Price 9 sharedPrice 2898 := by
  refine ⟨fun _ h => shared_nine h, ?_⟩
  intro hp
  have hu := shared_limit (a:=1) (b:=2898) (by simpa using hp)
  omega

end Ternary.Joint
