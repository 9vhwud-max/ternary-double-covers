import Ternary.RingBudgetPay

/-! From distinct physical heavy corners to cash. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}


variable {y : Window d}

def Hit (L : List (Box d)) (x y : Window d) :=
  4 ≤ count L y ∧ ∃ i j, Gold L i x ∧ Gold L j x ∧ i ≠ j ∧
    ∃ a b : Fin 3, y = put (put x i (some a)) j (some b)

theorem ord_arm (h : Double L) (w : Five L) (e : 18 < Junction.bill L x)
    (a : Gold L i x) (k : Fin 3) (ne : put x i (some k) ≠ x) :
    arm L (put x i (some k)) = 1 := by
  have n := (Junction.large_full e).1
  obtain ⟨b,c,p⟩ := HubBox.centre h (Junction.branches (by omega : Junction.bill L x ≠ 0)).1
  obtain ⟨pb,pc,q⟩ := p.sides h (step_gold a)
  have f (b c : Box d) (p : Centre L x b c) : arm L (flip b x i) = 1 := by
    have pos : count L (flip b x i) ≠ 0 := by
      have m := Free.Cross.move p.2.1 i
      rw [←Carrier.point_size];intro z
      rw [List.length_eq_zero_iff.mp z] at m;contradiction
    have t := positive h ((fixed L i x _).mpr a.1.1) pos
    have u := (HubBox.profile h p a (five w n)).2.2
    exact ite_eq_left ⟨t,Nat.lt_succ_of_le u⟩
  let F := fun u : Cut => if u = some k then 1 else 0
  have t := order _ _ _ pb pc q (at_side p.2.1 i) (at_side p.2.2.1 i) F
  have l : sum4 F = 1 := by
    rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with rfl|rfl|rfl <;> simp [F,sum4,sum3]
  have v : axis x i ≠ some k := fun m => ne (m ▸ put_back x i)
  rw [l] at t
  simp only [F,show none ≠ some k by simp,ite_false,v,Nat.zero_add] at t
  split at t
  · rename_i a
    have m := f b c p
    unfold Chart.flip at m; rw [a] at m; exact m
  split at t
  · rename_i a
    have m := f c b p.swap
    unfold Chart.flip at m; rw [a] at m; exact m
  contradiction

private theorem ordinary (e : 18 < Junction.bill L x) (a : Gold L i x) :
    axis x i ≠ none := by
  intro q
  have h := (step_gold a).2
  rw [←q,put_back] at h
  have := (Junction.branches (by omega : Junction.bill L x ≠ 0)).1.1
  omega

private theorem onepath (h : Double L) (w : Five L) (e : 18 < Junction.bill L x)
    (a : Gold L i x) (b : Gold L j x) (ij : i ≠ j) {r t : Fin 3}
    (qy : y = put (put x i (some r)) j (some t)) (m : 4 ≤ count L y)
    (f : Window d → Nat) :
    f y ≤ allAt i (fun p => arm L p * scan (mask L) f p) x := by
  let p := put x i (some r)
  have ne : p ≠ x := by
    intro v
    have q : y = put x j (some t) := by rw [qy,show put x i (some r) = x from v]
    have := positive h (show OnWeak L j y by rw [q,fixed]; exact b.1.1) (by omega)
    omega
  have lightp : light j p = 1 := by
    simp only [p,light,axis_put_other _ _ _ _ ij,ordinary e b,ite_false]
  have lighty : light j y = 1 := by simp [light,qy,axis_put_self]
  have entry (k : Fin d) (u : Window d) (v : Fin 3) (g : Window d → Nat) :
      g (put u k (some v)) ≤ allAt k g u := by
    rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;>
      simp only [allAt,sum4,sum3] <;> omega
  apply Nat.le_trans _ (entry i x r _)
  rw [ord_arm h w e a r ne,Nat.one_mul]
  apply Nat.le_trans _ (sumI_ge _ j)
  have mj : mask L j = 1 := ite_eq_left ⟨x,e,b⟩
  rw [mj,Nat.one_mul,row,show light j (put x i (some r)) = 1 from lightp,Nat.one_mul]
  apply Nat.le_trans _ (entry j p t _)
  change f y ≤ light j (put (put x i (some r)) j (some t)) * _
  rw [←qy,lighty,Nat.one_mul];exact Nat.le_refl _

theorem double (h : Double L) (w : Five L) (e : 18 < Junction.bill L x)
    (z : Hit L x y) (f : Window d → Nat) :
    2*f y ≤ paths L (mask L) f x := by
  obtain ⟨m,i,j,a,b,ij,r,t,q⟩ := z
  have u := onepath h w e a b ij q m f
  rw [put_comm _ _ _ _ _ ij] at q
  have v := onepath h w e b a ij.symm q m f
  have s (k) :
      f y * (if k=i then 1 else 0) + f y * (if k=j then 1 else 0) ≤
        if Gold L k x then allAt k (fun p => arm L p * scan (mask L) f p) x else 0 := by
    by_cases ki : k=i
    · subst k;simp [ij,a,u]
    by_cases kj : k=j
    · subst k;simp [ki,b,v]
    simp [ki,kj]
  have g := sumI_mono s
  rw [sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one] at g
  rw [Nat.two_mul];exact g

private theorem linear (L : List (Box d)) (M : Fin d → Nat) (x : Window d)
    (f g : Window d → Nat) :
    paths L M (fun t => f t + g t) x = paths L M f x + paths L M g x := by
  have add (i : Fin d) (f g : Window d → Nat) (x : Window d) :
      allAt i (fun t => f t + g t) x = allAt i f x + allAt i g x := by
    simp only [allAt,sum4,sum3];omega
  have sc (x : Window d) : scan M (fun t => f t + g t) x = scan M f x + scan M g x := by
    simp only [scan,row,Nat.mul_add,add,sumI_add]
  unfold paths;rw [←sumI_add]
  apply congrArg sumI;funext i
  by_cases a : Gold L i x <;> simp only [a,ite_true,ite_false,Nat.zero_add,sc,Nat.mul_add,add]

theorem many (h : Double L) (w : Five L) (e : 18 < Junction.bill L x)
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y) (f : Window d → Nat) :
    2 * total D f ≤ paths L (mask L) f x := by
  induction D generalizing f with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ny,ns⟩ := List.nodup_cons.mp nd
    let g := fun t => if t=y then f t else 0
    let r := fun t => if t=y then 0 else f t
    have eq : (fun t => g t + r t) = f := by
      funext t;by_cases v : t=y <;> simp [g,r,v]
    have l := linear L (mask L) x g r
    rw [eq] at l
    have a := double h w e (z y (by simp)) g
    rw [show g y = f y by simp [g]] at a
    have b := ih ns (fun t p => z t (List.mem_cons_of_mem _ p)) r
    have tt : total ys r = total ys f := by
      clear a b ns l z ih nd
      induction ys with
      | nil => rfl
      | cons u t ih =>
        simp only [List.mem_cons,not_or] at ny
        rw [total_cons,total_cons,ih ny.2,show r u = f u by simp [r,Ne.symm ny.1]]
    rw [tt] at b
    rw [total_cons];omega

theorem count_routes (h : Double L) (w : Five L) (e : 18 < Junction.bill L x)
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y) :
    2 * D.length ≤ routes L (mask L) x := by
  have t := many h w e nd z (dark L)
  have q : total D (dark L) = D.length := by
    clear nd t
    induction D with
    | nil => rfl
    | cons y ys ih =>
      have a : dark L y = 1 := ite_eq_left (z y (by simp)).1
      rw [total_cons,a,ih (fun t p => z t (List.mem_cons_of_mem _ p)),List.length_cons,
        Nat.add_comm]
  rw [q] at t;exact t

theorem cleared_two (h : Double L) (w : Five L) (e : 18 < Junction.bill L x)
    {D : List (Window d)} (nd : D.Nodup) (z : ∀ y ∈ D, Hit L x y) (t : 2 ≤ D.length) :
    levy L (mask L) x ≤ 336 ∧ (8 ≤ D.length → levy L (mask L) x = 0) := by
  have := count_routes h w e nd z
  have := max_bill L x
  unfold levy wt;rw [ite_eq_left e]; split <;> omega

theorem cheap_hit (h : Double L) (w : Five L) (e : 18 < Junction.bill L x)
    (z : Hit L x y) (t : sharing L y ≤ 72) : net L x ≤ 360 := by
  have := double h w e z (rate L)
  have := rate_floor (k:=15) z.1 (by decide) (by omega)
  have := max_bill L x
  unfold net wt;rw [ite_eq_left e];split <;> omega
end Ternary.Active.Refine.Foot.Offset.Front.Purse
