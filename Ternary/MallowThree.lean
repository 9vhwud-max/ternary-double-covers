import Ternary.MallowMass

/-! Small modular sections and a transverse inequality for all three directions. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

variable {L : List (Box 3)}

theorem sum3table (L : List (Box 3)) (f : Nat → Nat) :
    total L (fun x => f (pairs x)) = c30 (raw3 L)*f 0 + c31 (raw3 L)*f 1 +
        c32 (raw3 L)*f 2 + c33 (raw3 L)*f 3 := by
  rw [Joint.profile]
  simp [maskSum,pop,c30,c31,c32,c33,raw3,shape,Nat.add_mul]
  omega

theorem wt_raw (L : List (Box 3)) : wt (raw3 L) = L.length := by
  simpa only [wt,total_const,Nat.one_mul,Nat.mul_one] using
    (sum3table L (fun _ => 1)).symm

theorem low3 (h : Modular L) : (c30 (raw3 L) + 2*c31 (raw3 L)) % 4 = 2 := by
  have ht := residue h
  rw [sum3table L (fun n => 2^n)] at ht
  change (_*1 + _*2 + _*4 + _*8) % 4 = 2 at ht
  simp only [P0] at ht ⊢; omega

theorem layer3 (h : Modular L) :
    54 ≤ 9*c30 (raw3 L) + 10*c31 (raw3 L) + 6*c32 (raw3 L) ∧
    6 ≤ 3*c30 (raw3 L) + 2*c31 (raw3 L) := by
  have test (f : List Nat) : allWeight 3 (fun t => 50400*coeff f t) 0 ≤
      total L (fun b => Active.Modular.budget 3 (coeff f) (pairs b)) :=
    Active.Modular.layer (coeff f) h
  simp only [sum3table L (Active.Modular.budget 3 _)] at test
  constructor
  · have hh : 453600 ≤ c30 (raw3 L)*75600 + c31 (raw3 L)*84000 +
        c32 (raw3 L)*50400 + c33 (raw3 L)*0 := test [0,0,1]
    simp only [P0] at hh ⊢; omega
  · have hh : 50400 ≤ c30 (raw3 L)*25200 + c31 (raw3 L)*16800 +
        c32 (raw3 L)*0 + c33 (raw3 L)*0 := test [0,0,0,1]
    simp only [P0] at hh ⊢; omega

theorem three_exact (h : Modular L) (n : L.length = 11) : Double L := by
  apply at_min h
  rw [sum3table L (fun n => 2^n)]
  have hw := (wt_raw L).trans n
  unfold wt at hw
  have hv := Active.Modular.volume h
  rw [sum3table L (fun n => 2^n)] at hv
  have := low3 h
  obtain ⟨f,g⟩ := layer3 h
  simp only [Nat.pow_zero, Nat.reducePow, Nat.reduceMul, Nat.mul_one, P0] at hv hw f g this ⊢
  omega

theorem three_opt (h : Modular L) (n : wt (raw3 L) = 11) : raw3 L ∈ small11 := by
  apply (plane (three_exact h ((wt_raw L).symm.trans n))).opt n

def row (a i j p k q : Nat) : Prop :=
    6 ≤ a + 2*i + 2*((j+2*p)/3+(k+2*q)/3) ∧
    (a = 0 → i = 0 → j = 0 → p ≠ 1) ∧
    (a = 0 → i = 0 → k = 0 → q ≠ 1)

private theorem lone (h : Modular L) {i j : Fin 3} (ij : i ≠ j) (v : Fin 3)
    (zero : C (restrictList L i v) 0 = 0) : Y L i j v ≠ 1 := by
  obtain ⟨k,e⟩ := two_cut L i j ij v
  rw [e]; exact not_one (Active.Modular.restrict h i v) zero k

theorem blank_pair (h : Modular L) {i j : Fin 3} (ij : i ≠ j)
    (a : C L 0 = 0) (b : Xi L i = 0) (c : Xi L j = 0) : Xij L i j ≠ 1 := by
  intro hp
  have hv (v : Fin 3) : Y L i j v = 0 := by
    have := Y_cap L i j ij v
    have := one_cut L i v
    have := lone h ij v (by omega)
    omega
  have hs := Y_sum L i j ij
  rw [sum3,hv,hv,hv] at hs
  omega

private theorem parts (f : Fin 3 → Nat) :
    sum3 (fun v => f v / 3) ≤ sum3 f / 3 := by simp only [sum3]; omega

theorem row_cost (h : Modular L) {i j k : Fin 3} (fr : Wren.Frame i j k) :
    row (C L 0) (Xi L i) (Xi L j) (Xij L i j) (Xi L k) (Xij L i k) := by
  refine ⟨?_,blank_pair h fr.1,blank_pair h fr.2.1⟩
  have aux (v : Fin 3) :
      2 ≤ C (restrictList L i v) 0 + 2*(Y L i j v / 3 + Y L i k v / 3) := by
    have hh := low (Active.Modular.restrict h i v)
    rw [← two_columns L fr] at hh
    by_cases e : C (restrictList L i v) 0 = 0
    · have := lone h fr.1 v e
      have := lone h fr.2.1 v e
      omega
    · omega
  have hs := empty_faces L i
  have u := parts (Y L i j)
  have v := parts (Y L i k)
  rw [Y_sum L i j fr.1] at u
  rw [Y_sum L i k fr.2.1] at v
  have := aux 0; have := aux 1; have := aux 2
  simp only [sum3] at hs u v
  omega

def Rows (x : P3) : Prop :=
  let a := c30 x
  let i := x.1.1.2
  let j := x.1.2.1
  let k := x.2.1.1
  let p := x.1.2.2
  let q := x.2.1.2
  let r := x.2.2.1
  row a i j p k q ∧ row a j i p k r ∧ row a k i q j r ∧
    (a = 0 → i ≠ 1 ∧ j ≠ 1 ∧ k ≠ 1)

theorem rows_raw (h : Modular L) : Rows (raw3 L) := by
  rw [raw_view]
  have t := row_cost h (i := 0) (j := 1) (k := 2) (by unfold Wren.Frame; decide)
  have u := row_cost h (i := 1) (j := 0) (k := 2) (by unfold Wren.Frame; decide)
  have v := row_cost h (i := 2) (j := 0) (k := 1) (by unfold Wren.Frame; decide)
  rw [Xij_symm L 1 0] at u
  rw [Xij_symm L 2 0,Xij_symm L 2 1] at v
  exact ⟨t,u,v,fun e => ⟨not_one h e _,not_one h e _,not_one h e _⟩⟩

end Ternary.Mallow
