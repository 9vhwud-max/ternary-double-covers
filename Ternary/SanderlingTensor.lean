import Ternary.RedpollRoot

namespace Ternary.Sanderling
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Merganser
variable {d a b r t k : Nat} {U V f g : Weight d}

/-! Crossed terms in an integer product moment. -/

section
/-- The signed error of the two crossed terms is second order. -/
theorem pair_cost {x y u v B : Nat}
    (hx : x*u≤B) (hy : y*v≤B)
    (hxy : a*x≤(a+1)*y) (hyx : a*y≤(a+1)*x)
    (huv : a*u≤(a+1)*v) (hvu : a*v≤(a+1)*u) :
    a^2*(x*v+y*u)≤(2*a^2+1)*B := by
  have aux {m n s t : Nat} (hm : m*s≤B) (hn : n*t≤B)
      (he : a*m≤(a+1)*n) (hf : a*t≤(a+1)*s) (h : n≤m) :
      a^2*(m*t+n*s)≤(2*a^2+1)*B := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le h
    have := Nat.mul_le_mul_left (a^2) hm
    have := Nat.mul_le_mul_left (a^2) hn
    subst m
    rcases Nat.le_total t s with h1|h1
    · have := Nat.mul_le_mul_left (a^2*z) h1
      grind
    · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le h1
      subst t
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul] at he hf
      have hd := Nat.mul_le_mul (Nat.le_of_add_le_add_left he) (Nat.le_of_add_le_add_left hf)
      have hp := Nat.mul_le_mul_right s (Nat.le_add_right n z)
      grind
  rcases Nat.le_total y x with h|h
  · exact aux hx hy hxy hvu h
  · rw [Nat.add_comm (x*v)]
    exact aux hy hx hyx huv h

theorem factor {α : Type} (L : List α) (f : α → Nat) (n : Nat) :
    total L (fun i => f i*n) = total L f*n := by
  induction L <;> simp_all [Nat.add_mul]

/-- Integrate the crossed bound twice, with arbitrary nonnegative
integer weights already included in the three functions. -/
theorem integrate {α : Type} (L : List α) (x y w : α → Nat)
    {B : Nat} (h : ∀ i j, a^2*(x i*y j+y i*x j)≤(2*a^2+1)*B*w i*w j) :
    (2*a^2)*(total L x*total L y)≤(2*a^2+1)*B*(total L w)^2 := by
  have h1 (i) :
      a^2*(x i*total L y+y i*total L x)≤(2*a^2+1)*B*w i*total L w := by
    simpa only [total_plus,total_scale] using
      total_le L _ _ (fun j _ => h i j)
  have h2 := total_le L _ _ (fun i _ => h1 i)
  simp only [total_scale,total_plus,factor] at h2
  grind

theorem contract {α : Type} (L : List α) (x y w : α → Nat)
    {B : Nat} (h : ∀ i, x i*y i≤B)
    (hx : ∀ i j, a*x i≤(a+1)*x j)
    (hy : ∀ i j, a*y i≤(a+1)*y j) :
    (2*a^2)*(total L (fun i => w i*x i)*total L (fun i => w i*y i)) ≤
      (2*a^2+1)*B*(total L w)^2 := by
  apply integrate
  intro i j
  have hm := pair_cost (h i) (h j) (hx i j) (hx j i) (hy i j) (hy j i)
  have := Nat.mul_le_mul_right (w i*w j) hm
  grind
end

/-! Arbitrary rectangular weights on the four-letter cube. -/

section
/-- An unnormalised sum on any rectangular product of weights. -/
def acc (U f : Weight d) := census 1 1 (fun v => U v*f v)
def mass (U : Weight d) := census 1 1 U

def lift (w : Cut → Nat) (U : Weight d) : Weight (d+1) :=
  fun v => w v.1*U v.2

def Product : {d : Nat} → Weight d → Prop
  | 0, _ => True
  | n+1, X => ∃ w : Cut → Nat, ∃ Y : Weight n, X = lift w Y ∧ Product Y

def face (f : Weight (d+1)) (s : Cut) : Weight d := fun x => f (s,x)

theorem acc_add (U f g : Weight d) :
    acc U (fun v => f v+g v) = acc U f+acc U g := by
  simp only [acc,Nat.mul_add,census_add]

theorem acc_mul (U f : Weight d) (c : Nat) :
    acc U (fun v => c*f v) = c*acc U f := by
  simp only [acc,Nat.mul_left_comm _ c,census_mul]

theorem acc_const (U : Weight d) (c : Nat) :
    acc U (fun _ => c) = c*mass U := by
  simp only [acc,mass,Nat.mul_comm _ c,census_mul]

theorem acc_mono (U : Weight d) (h : ∀ x, f x≤g x) :
    acc U f≤acc U g := census_mono 1 1 (fun x => Nat.mul_le_mul_left _ (h x))

def four : List Cut := [none,some 0,some 1,some 2]

theorem by_row (w : Cut → Nat) (U : Weight d) (f : Weight (d+1)) :
    acc (lift w U) f = total four (fun i => w i*acc U (face f i)) := by
  unfold acc
  rw [census]
  simp only [lift,face,Nat.one_mul,
    Nat.mul_assoc,census_add,census_mul, four,total_cons,total_nil,Nat.add_zero,Nat.add_assoc]

theorem row_mass (w : Cut → Nat) (U : Weight d) :
    mass (lift w U) = total four w*mass U := by
  unfold mass
  rw [census]
  simp only [lift,Nat.one_mul,census_add,census_mul,four,total_cons,total_nil,Nat.add_zero]
  grind

def Smooth (a : Nat) (f : Weight d) :=
  ∀ (v : Window d) (i : Fin d) (z : Cut), a*f v ≤ (a+1)*f (put v i z)

theorem smooth_face {f : Weight (d+1)} (h : Smooth a f) (s : Cut) :
    Smooth a (face f s) := fun x i z => h (s,x) i.succ z

theorem smooth_row {f : Weight (d+1)} (h : Smooth a f) (U : Weight d) (s t : Cut) :
    a*acc U (face f s) ≤ (a+1)*acc U (face f t) := by
  rw [←acc_mul,←acc_mul]
  exact acc_mono U (fun x => h (s,x) 0 t)
end

/-! A multiplicative bounded differences inequality without real numbers. -/

section
/-- An integer form of tensorisation for a pair of local exponentials.
The bound need not depend on the size of any individual support. -/
theorem tensor (hU : Product U) (hf : Smooth a f) (hg : Smooth a g)
    (hfg : ∀ x, f x*g x≤b) :
    (2*a^2)^d*(acc U f*acc U g) ≤ (2*a^2+1)^d*b*(mass U)^2 := by
  induction d with
  | zero =>
    have := Nat.mul_le_mul_left (U ()^2) (hfg ())
    simp only [acc,mass,census,Nat.pow_zero]
    grind
  | succ n ih =>
    obtain ⟨w,V,rfl,hV⟩ := hU
    let X := fun i => acc V (face f i)
    let Y := fun i => acc V (face g i)
    let A := (2*a^2)^n
    have hp (i) : A*X i*Y i ≤ (2*a^2+1)^n*b*(mass V)^2 := by
      rw [Nat.mul_assoc]
      exact ih hV (smooth_face hf i) (smooth_face hg i) (fun v => hfg (i,v))
    have hx (i j) : a*(A*X i) ≤ (a+1)*(A*X j) := by
      rw [Nat.mul_left_comm a A,Nat.mul_left_comm (a+1) A]
      exact Nat.mul_le_mul_left _ (smooth_row hf V i j)
    have hc := contract four (fun i => A*X i) Y w hp hx (smooth_row hg V)
    rw [show (fun i => w i*(A*X i)) = (fun i => A*(w i*X i)) by
      funext i; rw [Nat.mul_left_comm], total_scale] at hc
    rw [by_row,by_row,row_mass,Nat.pow_succ (2*a^2),Nat.pow_succ (2*a^2+1)]
    change (2*a^2)^n*(2*a^2)*(total four (fun i => w i*X i)*
      total four (fun i => w i*Y i)) ≤ _
    unfold A at hc
    grind
end

end Ternary.Sanderling
