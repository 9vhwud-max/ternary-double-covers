import Ternary.VaultPack

/-! Integral second moments on ordinary two-dimensional sections. -/
namespace Ternary.Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {x y z u : Window d}
  {b c : Box d}

private def face (i j : Fin d) (f : Window d → Nat) := allAt i (allAt j f)

private theorem comm (ne : i ≠ j) (f : Window d → Nat) : face i j f = face j i f := by
  funext y
  simp only [face,allAt,sum4,sum3,put_comm y i j _ _ ne]
  omega

private theorem sym (ne : i ≠ j) (f g : Window d → Nat) :
    census 1 1 (fun x => g x * face i j f x) =
    census 1 1 (fun x => f x * face i j g x) := by
  rw [comm ne g]
  unfold face
  rw [sum_rows i g,sum_rows j f]
  simp only [Nat.mul_comm]

private theorem extract (ne : i ≠ j) (f g : Window d → Nat) :
    face i j (fun y => g y * face i j f y) x = face i j g x * face i j f x := by
  have eq (v w) : face i j f (put (put x i v) j w) = face i j f x := by
    rw [comm ne f]
    have h (p) (i : Fin d) (v) (F : Window d → Nat) :
        allAt i F (put p i v) = allAt i F p := by simp only [allAt,put_twice]
    change allAt j (allAt i f) (put (put x i v) j w) = _
    rw [h]
    change face j i f (put x i v) = _
    rw [comm ne.symm f]
    exact h x i v (allAt j f)
  change allAt i (allAt j _) x = allAt i (allAt j g) x * _
  simp only [allAt,sum4,sum3,eq,Nat.add_mul]

private theorem closed (g : Fin d → Nat) (s : Fin d → Cut)
    (a : SpanT.area g s x) (v : g i = 1) (k : Fin 3) :
    SpanT.area g s (put x i (some k)) := by
  intro j
  by_cases t : i=j
  · subst j;simp [axis_put_self,v]
  rw [axis_put_other _ _ _ _ t];exact a j

private theorem face9 (ne : i ≠ j) (g : Fin d → Nat) (s : Fin d → Cut)
    (a : SpanT.area g s x) (v : g i = 1) (w : g j = 1) :
    face i j (SpanT.grid g s) x = 9 := by
  have star (y : Window d) : ¬ SpanT.area g s (put y j none) := by
    intro z;have := z j;simp [w,axis_put_self] at this
  have bad (k) : ¬ SpanT.area g s (put (put x i none) j k) := by
    intro z;have := z i;simp [v,axis_put_other _ j i _ ne.symm,axis_put_self] at this
  have ok (k l) := closed g s (closed g s a v k) w l
  simp [face,allAt,sum4,sum3,SpanT.grid,star,bad,ok]

private theorem plane (ne : i ≠ j) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ k, g k ≤ 1) (size : sumI g = 5)
    (v : g i = 1) (w : g j = 1) (f : Window d → Nat)
    (inside : ∀ x, f x ≠ 0 → SpanT.area g s x) :
    3 * census 1 1 f ≤ census 1 1 (fun x => f x * face i j f x) + 54 := by
  let G := SpanT.grid g s
  have bound (n : Nat) : 3*n ≤ n*n+2 := by
    by_cases a : 3 ≤ n
    · have := Nat.mul_le_mul_right n a;omega
    rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl <;> decide
  have t (x) : 3 * (G x * face i j f x) ≤
      (G x * face i j f x) * face i j f x + 2 * G x := by
    have h := Nat.mul_le_mul_left (G x) (bound (face i j f x))
    rw [Nat.mul_add,Nat.mul_left_comm,←Nat.mul_assoc (G x),Nat.mul_comm _ 2] at h
    exact h
  have m := census_mono 1 1 t
  have vol : census 1 1 G = 243 := by rw [SpanT.volume g s bits,size]
  rw [census_mul,census_add,census_mul,vol,sym ne f G,sym ne f (fun y => G y * face i j f y)] at m
  have a (x) : f x * face i j G x = 9 * f x := by
    by_cases z : f x = 0
    · simp [z]
    rw [face9 ne g s (inside x z) v w,Nat.mul_comm]
  have b (x) : f x * face i j (fun y => G y * face i j f y) x = 9 * (f x * face i j f x) := by
    rw [extract ne,←Nat.mul_assoc,a,Nat.mul_assoc]
  simp only [a,b,census_mul] at m
  omega

private theorem plane_upper (h : Double L) (w : Five L)
    (Q : Window d → Prop) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ k, g k ≤ 1) (inside : ∀ x, Q x → SpanT.area g s x)
    (exp : ∀ x, Q x → 18 < Junction.bill L x)
    (act : ∀ x, Q x → ∀ k, g k = 1 → Gold L k x) (v : g i = 1) (q : Q x) :
    ∀ t : Bool, (t = true → ∀ y, Q y → RegularPeak L y) →
    sumI (fun j => dropAxis g i j * face i j (fun y => if Q y then 1 else 0) x) ≤
      (if t then 6 else 8) := by
  intro tier reg
  let f := fun y => if Q y then 1 else 0
  let M := dropAxis g i
  let A := fun y => sumI (fun j => M j * allAt j f y)
  have t : sumI (fun j => M j * face i j f x) = allAt i A x := by
    simp only [face,allAt,sum4,sum3,A,Nat.mul_add,sumI_add]
  rw [t]
  have z : A (put x i none) = 0 := by
    have b (j) : M j * allAt j f (put x i none) = 0 := by
      by_cases m : i=j
      · subst j;simp [M,dropAxis]
      have n (k) : ¬ Q (put (put x i none) j k) := by
        intro u
        have r := inside _ u i
        simp [v,axis_put_other _ j i _ (Ne.symm m),axis_put_self] at r
      simp [allAt,sum4,sum3,f,n]
    simp only [A,b,sumI_zero]
  have a := act x q i v
  have e := exp x q
  have n := five w (Junction.large_full e).1
  have lim (u) : A (put x i u) + 1 ≤ crowd L (put x i u) := by
    let y := put x i u
    have le (j) : M j * allAt j f y + (if j=i then 1 else 0) ≤ vote L y j := by
      by_cases m : j=i
      · subst j
        have o : serves L i y := keep (step_gold a).1 _
        simp [M,dropAxis,vote,o]
      by_cases b : g j=1
      · simp only [M,dropAxis,m,ite_false,b,Nat.one_mul,Nat.add_zero]
        exact vault_line h w Q exp (fun p r => act p r j b) _
      have b0 : g j = 0 := by have := bits j;omega
      simp [M,dropAxis,m,b0]
    have o := sumI_mono le
    rw [sumI_add,sumI_delta] at o
    exact o
  obtain ⟨b,c,p⟩ := HubBox.centre h (Junction.branches (by omega : Junction.bill L x ≠ 0)).1
  obtain ⟨pb,pc,ne⟩ := p.sides h (step_gold a)
  have ord : allAt i A x =
      A (put x i none) + A x + A (flip b x i) + A (flip c x i) := by
    have l := order _ _ _ pb pc ne (at_side p.2.1 i) (at_side p.2.2.1 i)
      (fun k => A (put x i k))
    rw [put_back] at l;exact l
  rw [ord,z]
  have l := lim (axis x i)
  rw [put_back] at l
  have m : A (flip b x i) + 1 ≤ crowd L (flip b x i) := lim _
  have o : A (flip c x i) + 1 ≤ crowd L (flip c x i) := lim _
  have r := (HubBox.profile h p a n).1
  cases tier
  · simp only [Bool.false_eq_true,ite_false];omega
  simp only [ite_true]
  have strong (b c : Box d) (p : Centre L x b c) : A (flip b x i) + 1 ≤ 2 := by
    let y := flip b x i
    have bx : arm L y = 1 := by
      have pos : count L y ≠ 0 := by
        have z := Free.Cross.move p.2.1 i
        rw [←point_size];intro u
        rw [List.length_eq_zero_iff.mp u] at z;contradiction
      have q := positive h ((fixed L i x _).mpr a.1.1) pos
      exact ite_eq_left ⟨q,Nat.lt_succ_of_le (HubBox.profile h p a n).2.2⟩
    have le (j) : M j * allAt j f y + (if j=i then 1 else 0) ≤ allAt j (origin L j) y := by
      by_cases m : j=i
      · subst j
        have eq : allAt i (origin L i) y = allAt i (origin L i) x := by
          simp only [allAt,y,Chart.flip,put_twice]
        obtain ⟨pb',pc',ne'⟩ := p.sides h (step_gold a)
        have u := order _ _ _ pb' pc' ne' (at_side p.2.1 i)
          (at_side p.2.2.1 i) (fun k => origin L i (put x i k))
        rw [put_back] at u
        have ok : origin L i x = 1 := ite_eq_left ⟨reg rfl x q,a⟩
        rw [ok] at u
        simp only [M,dropAxis,ite_true,Nat.zero_mul,Nat.zero_add,eq]
        exact Nat.le_trans (by omega : 1 ≤ sum4 (fun k => origin L i (put x i k))) (Nat.le_refl _)
      by_cases b : g j=1
      · simp only [M,dropAxis,m,ite_false,b,Nat.one_mul,Nat.add_zero]
        have z (u) : f (put y j u) ≤ origin L j (put y j u) := by
          by_cases t : Q (put y j u)
          · simp [f,t,origin,act _ t j b,reg rfl _ t]
          simp [f,t]
        exact Nat.add_le_add (z none)
          (Nat.add_le_add (Nat.add_le_add (z (some 0)) (z (some 1))) (z (some 2)))
      have b0 : g j = 0 := by have := bits j;omega
      simp [M,dropAxis,m,b0]
    have a1 := sumI_mono le
    rw [sumI_add,sumI_delta] at a1
    have a2 := cap_arm w y
    rw [fanout,bx,Nat.one_mul] at a2
    exact Nat.le_trans a1 a2
  have := strong b c p
  have := strong c b p.swap
  omega

private theorem plane_limit (h : Double L) (w : Five L)
    (Q : Window d → Prop) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) (exp : ∀ x, Q x → 18 < Junction.bill L x)
    (meet : ∀ x, Q x → ∀ i, Gold L i x → g i = 1)
    (tier : Bool) (reg : tier = true → ∀ x, Q x → RegularPeak L x) :
    fund Q (fun _ => 1) ≤ (if tier then 36 else 54) := by
  have act (x) (q : Q x) : ∀ i, g i = 1 → Gold L i x := by
    have a (k) : HubBox.g L x k ≤ g k := by
      by_cases t : Gold L k x
      · simp [HubBox.g,t,meet x q k t]
      simp [HubBox.g,t]
    have b : sumI (HubBox.g L x) = sumI g := by rw [size];exact (Junction.large_full (exp x q)).1
    intro i v
    have c := (full_sum a b i).trans v
    unfold HubBox.g at c;split at c <;> first | assumption | contradiction
  obtain ⟨i,v⟩ := chooseOne bits (by omega)
  let M := dropAxis g i
  have m : sumI M = 4 := by have := dropped v;unfold M;omega
  let f := fun y => if Q y then 1 else 0
  let F := fun j y => f y * (M j * face i j f y)
  have low (j) : (3*census 1 1 f) * M j ≤ census 1 1 (F j) + 54 * M j := by
    by_cases l : M j = 0
    · simp [l]
    have ne : i ≠ j := by intro eq;subst j; simp [M,dropAxis] at l
    have u : g j = 1 := by have := bits j; unfold M dropAxis at l;split at l <;> omega
    have r : M j = 1 := by simp [M,dropAxis,ne.symm,u]
    simp only [F,r,Nat.one_mul,Nat.mul_one]
    apply plane ne g s bits size v u f
    intro x a;apply inside;unfold f at a;split at a <;> first | assumption | contradiction
  have high (x) : sumI (fun j => F j x) ≤ (if tier then 6 else 8) * f x := by
    have t : sumI (fun j => F j x) = f x * sumI (fun j => M j * face i j f x) := sumI_mul _ _
    rw [t]
    by_cases q : Q x
    · have o : f x = 1 := by simp [f,q]
      rw [o,Nat.one_mul,Nat.mul_one]
      exact plane_upper h w Q g s bits inside exp act v q tier reg
    simp [f,q]
  have a := sumI_mono low
  rw [sumI_add,sumI_mul,sumI_mul,m] at a
  have b := census_mono 1 1 high
  rw [census_sumI,census_mul] at b
  change census 1 1 f ≤ (if tier then 36 else 54)
  cases tier <;> simp at b ⊢ <;> omega

theorem vault_plane (h : Double L) (w : Five L)
    (Q : Window d → Prop) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) (exp : ∀ x, Q x → 18 < Junction.bill L x)
    (meet : ∀ x, Q x → ∀ i, Gold L i x → g i = 1) :
    fund Q (fun _ => 1) ≤ 54 :=
  plane_limit h w Q g s bits size inside exp meet false (by simp)

theorem vault_reg36 (h : Double L) (w : Five L)
    (Q : Window d → Prop) (g : Fin d → Nat) (s : Fin d → Cut)
    (bits : ∀ i, g i ≤ 1) (size : sumI g = 5)
    (inside : ∀ x, Q x → SpanT.area g s x) (reg : ∀ x, Q x → RegularPeak L x)
    (meet : ∀ x, Q x → ∀ i, Gold L i x → g i = 1) :
    fund Q (fun _ => 1) ≤ 36 :=
  plane_limit h w Q g s bits size inside (fun x q => by have := reg_high (reg x q);omega)
    meet true (fun _ => reg)

theorem vault_high54 (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P : Window d → Prop) (s : Fin d → Cut)
    (same : ∀ x, P x → ∀ i, mask L i = 0 → axis x i = s i) :
    fund (ExpPart L P) (fun _ => 1) ≤ 54 := by
  by_cases ex : ∃ x, ExpPart L P x
  case neg =>
    have z (x) : ¬ ExpPart L P x := fun q => ex ⟨x,q⟩
    simp [fund,z,census_const]
  obtain ⟨size,inside⟩ := vault_fibre cap P s same ex
  have bits (i) : mask L i ≤ 1 := by unfold mask;split <;> omega
  exact vault_plane h w _ (mask L) s bits size inside (fun _ q => q.2)
    (fun _ q i => (gold_mask cap q.2 i).mp)

theorem vault_pay (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P R : Window d → Prop) (s : Fin d → Cut)
    (same : ∀ x, P x → ∀ i, mask L i = 0 → axis x i = s i)
    (mass : 62 ≤ fund R (residue L) ∨
      (42 ≤ fund R (residue L) ∧ ∀ x, ExpPart L P x → RegularPeak L x)) :
    unpaid L R (ExpPart L P) = 0 ∧ 120 ≤ spareCash L R (ExpPart L P) := by
  have a := fund_cap L (ExpPart L P)
  have b := vault_high54 h w cap P s same
  unfold unpaid spareCash
  rcases mass with m | ⟨m,r⟩
  · omega
  have c : fund (ExpPart L P) (fun _ => 1) ≤ 36 := by
    by_cases ex : ∃ x, ExpPart L P x
    case neg =>
      have z (x) : ¬ ExpPart L P x := fun q => ex ⟨x,q⟩
      simp [fund,z,census_const]
    obtain ⟨size,inside⟩ := vault_fibre cap P s same ex
    have bits (i) : mask L i ≤ 1 := by unfold mask;split <;> omega
    exact vault_reg36 h w _ (mask L) s bits size inside r
      (fun _ q i => (gold_mask cap q.2 i).mp)
  omega

variable {n : Nat}

theorem vault_remove (h : Double L) (w : Five L) (cap : sumI (mask L) ≤ 5)
    (P : Fin n → Window d → Prop) (sp : Separate P)
    (s : Fin n → Fin d → Cut)
    (same : ∀ j x, P j x → ∀ i, mask L i = 0 → axis x i = s j i)
    (covers : ∀ x, 18 < Junction.bill L x → ∃ j, P j x)
    (mass : ∀ j, 62 ≤ fund (P j) (residue L) ∨
      (42 ≤ fund (P j) (residue L) ∧ ∀ x, ExpPart L (P j) x → RegularPeak L x)) :
    720*4^d + 16*census 1 1 (single L) + 560*census 1 1 (free L) +
      420*fund (offPool P) (residue L) + 240*census 1 1 (Junction.high L) +
      20*census 1 1 (Junction.spare L) + 120*n + 360*census 1 1 (Junction.large L) ≤
    720*(2^d*L.length) + 360*census 1 1 (Junction.charged L) := by
  let Q := fun i => ExpPart L (P i)
  have sq : Separate Q := fun i j x a b => sp i j x a.1 b.1
  have u := pooled h w cap P Q sp sq
  have a (j) : unpaid L (P j) (Q j) = 0 ∧ 120 ≤ spareCash L (P j) (Q j) :=
    vault_pay h w cap (P j) (P j) (s j) (same j) (mass j)
  have z (j) : unpaid L (P j) (Q j) = 0 := (a j).1
  have t := sumI_mono (fun j => (a j).2)
  have k : ∀ r : Nat, sumI (fun _ : Fin r => 120) = 120*r := by
    intro r;induction r with
    | zero => rfl
    | succ r ih => rw [sumI,ih];omega
  rw [k] at t;rw [funext z,sumI_zero] at u
  have line (x) : (if offPool Q x then tariff2345 L 1 30 12 36 x else 0) +
      360*Junction.large L x ≤ 360*Junction.charged L x := by
    by_cases e : 18 < Junction.bill L x
    · obtain ⟨j,p⟩ := covers x e
      have no : ¬ offPool Q x := fun a => a ⟨j,p,e⟩
      simp [no,Junction.large,Junction.charged,e,show Junction.bill L x ≠ 0 by omega]
    simp only [Junction.large,Junction.charged,tariff2345]
    (repeat' split) <;> omega
  have l := census_mono 1 1 line
  rw [census_add,census_mul,census_mul] at l
  unfold fund at u ⊢;omega

end Ternary.Active.Refine.Foot.Offset.Front.Purse
