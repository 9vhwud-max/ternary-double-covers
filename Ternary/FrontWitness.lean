import Ternary.FrontJoint

namespace Ternary.Active.Refine.Foot.Offset.Front
open Chart Lower Corner Cascade RG SupportCode OuterPay
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

def Hub (L : List (Box d)) (x : Window d) :=
  count L x = 2 ∧ 3 ≤ degree L x ∧ 0 < rich L x ∧
  ((crowd L x = 4 ∧ 5 ≤ degree L x + rich L x) ∨
    (crowd L x = 5 ∧ 9 ≤ degree L x + 3*rich L x))

theorem site (p : over L x ≠ 0) : Hub L x ∧ over L x ≤ 24 := by
  have := limited L x;have := subset L x
  unfold Hub over at *
  split at p
  · rename_i eq;rw [ite_eq_left eq]
    split at p
    · rename_i u;rw [ite_eq_left u];omega
    rename_i u; rw [ite_eq_right u]
    split at p
    · rename_i v;rw [ite_eq_left v];omega
    contradiction
  contradiction

theorem anchor (w : Five L) (p : Hub L x) :
    ∃ i u, Red L i x ∧ pure L i (put x i u) ∧ sumI (component L i) = 5 := by
  have g : ∃ i, Gold L i x := by
    apply Classical.byContradiction; intro n
    have f (i) : ¬Gold L i x := fun e => n ⟨i,e⟩
    have j := p.2.2.1
    simp [rich,f,sumI_zero] at j
  obtain ⟨i,r,u,e⟩ := g
  have := joint_count e.1.1
  have := e.1.2.2.1;have := e.1.2.2.2.1; have := w i
  exact ⟨i,u,r,e,by omega⟩

noncomputable def hubs (L : List (Box d)) :=
  census 1 1 (fun x => if Hub L x then 1 else 0)

theorem spread (h : Double L) (w : Five L) (m : L.length ≤ 2^d) :
    36*(2^d*(2^d-L.length)) + 28*census 1 1 (free L) + 21*highMass L < 24*hubs L := by
  have a : owing L ≤ 24*hubs L := by
    unfold owing hubs;rw [←census_mul]
    apply census_mono;intro x
    by_cases n : over L x = 0
    · rw [n];omega
    rw [ite_eq_left (site n).1,Nat.mul_one]
    exact (site n).2
  have := balance h w
  have := compulsory h
  have g := Nat.mul_le_mul_left (2^d) m
  rw [←Nat.mul_pow,show 2*2=4 by rfl] at g
  rw [Nat.mul_sub,←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem nine {L : List (Box 9)} (h : Double L) (w : Five L) (m : L.length < 512) :
    123201 ≤ census 1 1 (near L) ∧ 769 ≤ hubs L := by
  have s : L.length ≤ 2^9 := by omega
  have := (necessary h w s).1
  have := spread h w s
  omega

/-- A single productive island must be expensive in both tests.
This is a strict test even at m = 2^d. -/
theorem witness (h : Double L) (w : Five L) (m : L.length ≤ 2^d) :
    ∃ K x i u, Island L K (put x i u) i ∧ sumI (component L i) = 5 ∧
      census 1 1 K ≤ 1024 ∧ K x = 1 ∧ Hub L x ∧ Red L i x ∧ pure L i (put x i u) ∧
      3*subtotal K (single L) + 105*subtotal K (surplusMark L) < 5*subtotal K (over L) ∧
      11*census 1 1 K + 88*subtotal K (surplusMark L) < 24*subtotal K (near L) := by
  let f (x) := 180*count L x + 30*lateHole L x
  let g (x) := 180 + 37*single L x
  have bad : census 1 1 f < census 1 1 g := by
    have := compulsory h
    have := second h w
    have j := Nat.mul_le_mul_left (2^d) m
    rw [←Nat.mul_pow,show 2*2=4 by rfl] at j
    simp only [f,g,census_add,census_mul,census_count,census_const,show 1+3*1=4 by rfl]
    omega
  obtain ⟨K,b,cl,loss,path⟩ := minimal f g bad L
  have lossK : 180*subtotal K (count L) + 30*subtotal K (lateHole L) <
      180*census 1 1 K + 37*subtotal K (single L) := by
    simp only [f,g,Nat.mul_add,Nat.mul_left_comm (K _) 180,Nat.mul_left_comm (K _) 30,
      Nat.mul_left_comm (K _) 37,Nat.mul_comm (K _) 180,census_add,census_mul] at loss
    exact loss
  have r := local36 h w cl
  have s := local840 h w cl
  obtain ⟨x,n,j⟩ : ∃ x, K x ≠ 0 ∧ over L x ≠ 0 := by
    apply Classical.byContradiction;intro no
    have t (x) : K x * over L x = 0 := by
      by_cases k : K x = 0
      · simp [k]
      simp [show over L x = 0 from Classical.byContradiction (fun e => no ⟨x,k,e⟩)]
    have z : subtotal K (over L) = 0 := by simp [subtotal,t,census_const]
    omega
  have hub := (site j).1
  obtain ⟨i,u,o,p,sz⟩ := anchor w hub
  have z : K (put x i u) = 1 := by rw [cl x i (active o.1) u];have := b x; omega
  have fix (y) (t : K y ≠ 0) :=
    (fixed_outside p.1.1 (path (put x i u) y (by omega) t)).1
  have hs := size_bound _ _ _ b fix
  have loc : Island L K (put x i u) i :=
    ⟨b,cl,z,p.1.2.1,p.1.1,fun y => path _ y (by omega),fix,hs⟩
  have upper : subtotal K (load L) ≤ 60 * subtotal K (near L) := by
    have t := census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (bound w x).1)
    simp only [Nat.mul_left_comm (K _) 60,census_mul] at t
    exact t
  rw [sz] at hs
  exact ⟨K,x,i,u,loc,sz,hs,by have := b x;omega,hub,o,p,by omega,by omega⟩

end Ternary.Active.Refine.Foot.Offset.Front
