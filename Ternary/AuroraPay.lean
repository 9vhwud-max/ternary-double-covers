import Ternary.SurgePay

namespace Ternary.AuroraPay
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Surge
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
set_option maxHeartbeats 1000000

private noncomputable def tip (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Gold L i x then
    if Junction.Bridge L i x then (if crowd L x = 5 then 9 else 0)
    else if crowd L x = 4 then 15 else if crowd L x = 5 then 24 else 0
  else 0

private theorem point_cap (L : List (Box d)) (x : Window d) :
    5 * Junction.bill L x ≤ sumI (fun i => tip L i x) := by
  by_cases z : Junction.bill L x = 0
  · simp [z]
  have t := limited L x
  rcases (Junction.branches z).2 with ⟨a,_,_,b⟩ | ⟨a,_,_,b⟩
  · have o : 15 * Junction.rigid L x ≤ sumI (fun i => tip L i x) := by
      unfold Junction.rigid; rw [←sumI_mul]
      apply sumI_mono;intro j
      split
      · rename_i u;simp [tip,a,u.1,u.2]
      simp
    omega
  have k : Junction.rigid L x + Junction.ties L x ≤ Front.rich L x := by
    unfold Junction.rigid Junction.ties Front.rich;rw [←sumI_add]
    apply sumI_mono;intro i
    by_cases u : Junction.Bridge L i x
    · simp [u,u.1];split <;> decide
    simp [u]
  have o : 24 * Junction.rigid L x + 9 * Junction.ties L x ≤ sumI (fun i => tip L i x) := by
    unfold Junction.rigid Junction.ties;rw [←sumI_mul,←sumI_mul,←sumI_add]
    apply sumI_mono;intro j
    by_cases u : Junction.Bridge L j x
    · simp [tip,a,u,u.1];split <;> decide
    by_cases g : Gold L j x <;> simp [tip,a,u,g]
  have := Front.subset L x
  omega



/-- The only triple with base price 24 is 344. -/
def Top (L : List (Box d)) (i : Fin d) (x : Window d) :=
  Gold L i x ∧ allAt i (quoteAt L) x = 24

def Full (L : List (Box d)) (x : Window d) :=
  Front.rich L x = crowd L x

/-- A four has no premium unless all four incident directions are 344. -/
noncomputable def tops (L : List (Box d)) (x : Window d) :=
  sumI fun i => if Top L i x then 1 else 0

/-- An ordinary endpoint with spare incidence capacity. -/
def Loose (L : List (Box d)) (i : Fin d) (x : Window d) :=
  ∃ v, crowd L (put x i v) = 3 ∧ ¬Full L (put x i v)

def Costly (L : List (Box d)) (i : Fin d) (x : Window d) :=
  (Top L i x ∧ ∃ v, tops L (put x i v) = 4 ∧ crowd L (put x i v) = 4) ∨
  (allAt i (quoteAt L) x = 28 ∧ allAt i (Junction.steps L) x = 2 ∧
    ∃ v, 18 < Junction.bill L (put x i v))

def Joint (L : List (Box d)) (i : Fin d) (x : Window d) :=
  Gold L i x ∧ ¬Loose L i x ∧ Costly L i x

noncomputable def Q (L : List (Box d)) (x : Window d) :=
  sumI (fun i => if Joint L i x then 1 else 0)

noncomputable def debit (L : List (Box d)) (x : Window d) :=
  if crowd L x = 3 ∧ Full L x then 4 * Q L x
  else if crowd L x = 4 ∧ tops L x = 4 then 3 * Q L x
  else 0

private noncomputable def give (L : List (Box d)) (i : Fin d) (x : Window d) :=
  if Gold L i x then
    if crowd L x = 2 then 18
    else if crowd L x = 3 then
      (if ¬Full L x then 30 else if Joint L i x then 24 else 20)
    else if crowd L x = 4 ∧ Top L i x then
      (if Loose L i x then 15 else if Joint L i x then 18 else 20)
    else if crowd L x = 5 ∧ ¬ 18 < Junction.bill L x then 8 else 0
  else 0

private theorem top_le (L : List (Box d)) (x : Window d) : tops L x ≤ Front.rich L x := by
  apply sumI_mono;intro i
  by_cases g : Gold L i x <;> simp [Top,g] <;> split <;> decide

private theorem fixedJ (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Joint L i (put x i u) ↔ Joint L i x := by
  simp only [Joint,Top,Costly,Loose,gold_fixed,put_twice,allAt]

private theorem fixedT (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Top L i (put x i u) ↔ Top L i x := by simp only [Top,gold_fixed,allAt,put_twice]

private theorem fixedL (L : List (Box d)) (i : Fin d) (x : Window d) (u : Cut) :
    Loose L i (put x i u) ↔ Loose L i x := by simp only [Loose,put_twice]

private theorem row_cap (L : List (Box d)) (i : Fin d) (x : Window d) :
    allAt i (fun y => 2 * tip L i y) x ≤ allAt i (give L i) x := by
  by_cases g : Gold L i x
  case neg =>
    have z (u) : tip L i (put x i u) = 0 := ite_eq_right (mt (gold_fixed L i x u).mp g)
    simp [allAt,sum4,sum3,z]
  have s := (step_gold g).1
  obtain ⟨u,p⟩ := g.2
  obtain ⟨m,r,t,z,nd,nm,nr,nt,nz,tm,pat⟩ := p.1.2.2.2.2
  simp only [put_twice] at nm nr nt nz tm pat
  have atStar : m = none := by
    cases m with
    | none => rfl
    | some k =>
      have := pos_of_pure p k
      rw [put_twice] at this;omega
  subst m
  have ord (f : Window d → Nat) : allAt i f x =
      f (put x i none) + f (put x i r) + f (put x i t) + f (put x i z) := by
    cases r <;> cases t <;> cases z <;> simp [List.nodup_cons] at nd
    exact reorder ⟨nd.1.1,nd.1.2,nd.2⟩ (fun u => f (put x i u))
  have bridge (l : crowd L (put x i r) = 2) (m : crowd L (put x i t) = 4)
      (n : crowd L (put x i z) = 5) : Junction.Bridge L i x := by
    refine ⟨g,?_,?_⟩ <;> rw [ord] <;>
      simp [quoteAt,Junction.steps,nm,nr,nt,nz,l,m,n,Front.tariff,step]


  let loose := fun y => if crowd L y = 3 ∧ ¬Full L y then 1 else 0
  have bad : Loose L i x → 1 ≤ allAt i loose x := by
    rintro ⟨v,a⟩
    have k : loose (put x i v) = 1 := ite_eq_left a
    cases v with
    | none => simp only [allAt,sum4,k];omega
    | some c =>
      rcases (show c=0 ∨ c=1 ∨ c=2 by omega) with rfl|rfl|rfl <;> simp only [allAt,sum4,sum3,k] <;> omega
  rw [ord] at bad
  rw [ord,ord]
  simp only [tip,give,fixedJ,fixedL,fixedT,gold_fixed,Junction.sameLine,g,ite_true,tm]
  have price := ord (quoteAt L)
  have steps := ord (Junction.steps L)
  rcases pat with ⟨l,m,n⟩ | ⟨l,m,n⟩ | ⟨l,m,n⟩ | ⟨l,m,n⟩
  · simp [l,m,n]
    (repeat' split) <;> decide
  · by_cases big : 18 < Junction.bill L (put x i z)
    case neg =>
      simp [l,m,n,big];(repeat' split) <;> decide
    have c : Costly L i x := Or.inr (by
      simp [price,steps,quoteAt,Junction.steps,nm,nr,nt,nz,l,m,n,Front.tariff,step]
      exact ⟨z,big⟩)
    by_cases a : Loose L i x
    · have u := bad a
      simp [loose,l,m,n,tm] at u
      by_cases q : Full L (put x i r) <;> by_cases h : Full L (put x i t) <;>
        simp [l,m,n,Joint,a,q,h,big] at u ⊢ <;> split <;> decide
    have j : Joint L i x := ⟨g,a,c⟩
    simp [l,m,n,j,big]; (repeat' split) <;> decide
  · have p : Top L i x := ⟨g,by simp [price,quoteAt,nm,nr,nt,nz,l,m,n,Front.tariff]⟩
    by_cases a : Loose L i x
    · have u := bad a
      simp [loose,l,m,n,tm] at u
      have q : ¬ Full L (put x i r) := by intro h;simp [h] at u
      simp [l,m,n,p,a,q];split <;> decide
    simp [l,m,n,p,a];(repeat' split) <;> decide
  have k := bridge l m n
  simp [l,m,n,k];omega

private theorem lone (g : Gold L i x) (z : count L x = 0) : crowd L x = 1 := by
  obtain ⟨v,p⟩ := g.2
  have n : axis x i = none := by
    cases r : axis x i with
    | none => rfl
    | some k =>
      have l := pos_of_pure p k
      rw [put_twice,←r,put_back] at l;omega
  have l := p.2.1
  rw [axis_put_self] at l
  have f := p.1.2.2.1
  rw [l,←n,put_back] at f;exact f


private theorem cap (h : Double L) (w : Five L) (x : Window d) :
    sumI (fun i => give L i x) + 60*Vault.goldSeat L 1 x +
      60*dark L x + 60*Junction.large L x ≤ 60 + debit L x := by
  have all (k : Nat) (u : ∀ i, Gold L i x → give L i x ≤ k) :
      sumI (fun i => give L i x) ≤ k * Front.rich L x := by
    unfold Front.rich;rw [←sumI_mul]
    apply sumI_mono;intro i
    by_cases g : Gold L i x
    · simpa only [g,ite_true,Nat.mul_one] using u i g
    simp [give,g]
  have r := Front.subset L x
  have a := limited L x
  by_cases ex : ∃ i, Gold L i x
  case neg =>
    have ng (j) : ¬Gold L j x := fun p => ex ⟨j,p⟩
    have no : ¬ 18 < Junction.bill L x := by
      intro p
      have := (Junction.large_full p).1
      simp [Front.rich,ng,sumI_zero] at this
    simp [give,ng,sumI_zero,Vault.goldSeat,Junction.large,no,dark];split <;> omega
  obtain ⟨i,g⟩ := ex
  by_cases z : count L x = 0
  · have l := lone g z
    have no : ¬ 18 < Junction.bill L x := by
      intro p;have := five w (Junction.large_full p).1;omega
    simp [give,l,sumI_zero,Vault.goldSeat,z,Junction.large,no,dark,
      show ∃ i, Gold L i x from ⟨i,g⟩]
  have p := positive h g.1.1 z
  by_cases v : 18 < Junction.bill L x
  · have m := five w (Junction.large_full v).1
    simp [give,m,sumI_zero,Vault.goldSeat,p,Junction.large,v,dark]
  simp [Vault.goldSeat,p,Junction.large,v,dark]
  by_cases f : crowd L x = 3
  · by_cases d : Full L x
    · have t : sumI (fun i => give L i x) ≤ 20 * Front.rich L x + 4 * Q L x := by
        unfold Front.rich Q;rw [←sumI_mul,←sumI_mul,←sumI_add]
        apply sumI_mono;intro k
        by_cases q : Gold L k x
        · simp [give,f,d,q];split <;> decide
        simp [give,q]
      simp [debit,f,d];omega
    have t := all 30 (by intro k q; simp [give,f,d,q])
    unfold Full at d;omega
  by_cases b : crowd L x = 4
  · by_cases d : tops L x = 4
    · have t : sumI (fun i => give L i x) ≤ 15 * tops L x + 3 * Q L x := by
        unfold tops Q;rw [←sumI_mul,←sumI_mul,←sumI_add]
        apply sumI_mono;intro k
        by_cases q : Top L k x
        · by_cases e : Loose L k x
          · simp [give,b,q,q.1,e]
          have j : Joint L k x :=
            ⟨q.1,e,.inl ⟨q,axis x k,by rw [put_back]; exact ⟨d,b⟩⟩⟩
          simp [give,b,q,q.1,e,j]
        by_cases a : Gold L k x <;> simp [give,b,q,a]
      simp [debit,b,d];omega
    have t : sumI (fun i => give L i x) ≤ 20 * tops L x := by
      unfold tops;rw [←sumI_mul]
      apply sumI_mono;intro k
      by_cases q : Top L k x
      · simp [give,b,q,q.1];(repeat' split) <;> decide
      by_cases a : Gold L k x <;> simp [give,b,q,a]
    have := top_le L x;omega
  by_cases n : crowd L x = 2
  · have t := all 18 (by intro k q; simp [give,n,q])
    omega
  by_cases k : crowd L x = 5
  · have t := all 8 (by intro j q;simp [give,k,q,v])
    omega
  simp [give,n,f,b,k,sumI_zero]

theorem joint_price (h : Double L) (w : Five L) :
    20 * census 1 1 (Junction.bill L) + 60 * census 1 1 (dark L) +
      60 * census 1 1 (Junction.large L) ≤ 60 * 4^d + census 1 1 (debit L) := by
  have p := (Vault.prism_seats (L:=L) (K:=fun _ => 1) (by intro x i s u;rfl)).1
  have one (f : Window d → Nat) : subtotal (fun _ => 1) f = census 1 1 f := by
    simp only [subtotal,Nat.one_mul]
  simp only [one] at p
  have q := census_mono 1 1 (cap h w)
  simp only [census_add,census_mul,census_const,show 1+3*1=4 by rfl,census_sumI] at q
  have s (i) : 2 * census 1 1 (tip L i) ≤ census 1 1 (give L i) := by
    have a := census_mono 1 1 (row_cap L i)
    rw [average,average,census_mul] at a;omega
  have b := sumI_mono s
  rw [sumI_mul] at b
  have m := census_mono 1 1 (point_cap L)
  rw [census_mul,census_sumI] at m;omega

theorem joint_strict (h : Double L) (w : Five L) {g : Fin d → Window d → Nat}
    (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (budget : 60*4^d + census 1 1 (debit L) + 1140*Prism.chosen g ≤
      1140*census 1 1 (Prism.seen g) + 420*census 1 1 (residue L) +
      60*census 1 1 (Junction.large L)) :
    2^d < L.length := by
  have := joint_price h w
  have := Prism.union h ok
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

/-- Discard the hole seats entirely. Each light end can now be
priced on the physical boxes giving its two odd hits. -/
theorem onlyEnds (h : Double L) (w : Five L) :
    10*census 1 1 (Junction.bill L) + 120*census 1 1 (dark L) +
      30*census 1 1 (residue L) + 60*census 1 1 (Junction.large L) ≤
      30*(2^d*L.length) + census 1 1 (debit L) := by
  have endcap (x : Window d) :
      sumI (fun i => give L i x) + 120*dark L x + 30*residue L x +
        60*Junction.large L x ≤ 30*count L x + debit L x := by
    have c := cap h w x
    have e := carry_formula h x
    change count L x % 4 + 2*carry L x = 2 at e
    by_cases z : ∃ i, Gold L i x
    · obtain ⟨i,g⟩ := z
      by_cases n : count L x = 0
      · have a := lone g n
        simp [Vault.goldSeat,n,a,show ∃ k, Gold L k x from ⟨i,g⟩,residue,surplusMark,dark] at c ⊢
        omega
      have a := positive h g.1.1 n
      simp [a,dark,residue,surplusMark] at c ⊢
      omega
    have ng (k) : ¬Gold L k x := fun a => z ⟨k,a⟩
    have no : ¬18 < Junction.bill L x := by
      intro u
      have := (Junction.large_full u).1
      simp [Front.rich,ng,sumI_zero] at this
    simp [give,ng,sumI_zero,Junction.large,no,dark,residue,surplusMark]
    split <;> omega
  have q := census_mono 1 1 endcap
  simp only [census_add,census_mul,census_sumI,census_count] at q
  have s (i) : 2 * census 1 1 (tip L i) ≤ census 1 1 (give L i) := by
    have a := census_mono 1 1 (row_cap L i)
    rw [average,average,census_mul] at a;omega
  have b := sumI_mono s
  rw [sumI_mul] at b
  have m := census_mono 1 1 (point_cap L)
  rw [census_mul,census_sumI] at m;omega

end Ternary.AuroraPay
