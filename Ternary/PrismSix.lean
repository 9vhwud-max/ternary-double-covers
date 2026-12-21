import Ternary.VaultSix

/-! Uniform per-volume ceiling for the whole Junction bill, not only the peaks. -/
namespace Ternary.Vault
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i : Fin d} {x : Window d}

/-- The support visible to the line argument at a fixed productive degree. -/
noncomputable def goldSeat (L : List (Box d)) (t : Nat) (x : Window d) :=
  if crowd L x = t ∧ (if t=1 then count L x = 0 else count L x = 2) ∧
    ∃ i, Gold L i x then 1 else 0

/-- One fifth of these units is charged to each indicated direction. -/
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

private noncomputable def share (L : List (Box d)) (a b c : Nat)
    (i : Fin d) (x : Window d) :=
  vote L x i * (a * goldSeat L 1 x + b * goldSeat L 3 x + c * goldSeat L 4 x)

private theorem line_cap (L : List (Box d)) (i : Fin d) (x : Window d)
    (a b c : Nat) (lo5 : 24 ≤ a + 2*b) (lo4 : 30 ≤ a+b+2*c) (loB : 9 ≤ a+c) :
    allAt i (tip L i) x ≤ allAt i (share L a b c i) x := by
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
  have ex (u) : ∃ j, Gold L j (put x i u) := ⟨i,(gold_fixed L i x u).mpr g⟩
  rw [ord,ord]
  simp only [tip,gold_fixed,Junction.sameLine,g,ite_true,share,vote,keep s,Nat.one_mul,
    goldSeat,ex,nm,nr,nt,nz,tm]
  rcases pat with ⟨l,m,n⟩ | ⟨l,m,n⟩ | ⟨l,m,n⟩ | ⟨l,m,n⟩
  · by_cases k : Junction.Bridge L i x <;> simp [l,m,n,k] <;> omega
  · by_cases k : Junction.Bridge L i x <;> simp [l,m,n,k] <;> omega
  · by_cases k : Junction.Bridge L i x <;> simp [l,m,n,k] <;> omega
  simp [l,m,n,bridge l m n];omega

private theorem share_total (L : List (Box d)) (a b c : Nat) (x : Window d) :
    sumI (fun i => share L a b c i x) =
      a * goldSeat L 1 x + (3*b) * goldSeat L 3 x + (4*c) * goldSeat L 4 x := by
  have e (t) : crowd L x * goldSeat L t x = t * goldSeat L t x := by
    by_cases h : crowd L x = t
    · rw [h]
    simp [goldSeat,h]
  unfold share
  simp only [Nat.mul_comm (vote L x _),sumI_mul]
  change (_ + _ + _) * crowd L x = _
  rw [Nat.mul_comm,Nat.mul_add,Nat.mul_add,Nat.mul_left_comm (crowd L x) a,
    Nat.mul_left_comm (crowd L x) b,Nat.mul_left_comm (crowd L x) c,e,e,e,
    Nat.one_mul,←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm b,Nat.mul_comm c]

variable {K : Window d → Nat}

/-- Any nonnegative weight constant along serving lines, with flexible prices. -/
theorem prism_local (cl : ClosedOn L K) (a b c : Nat)
    (lo5 : 24 ≤ a + 2*b) (lo4 : 30 ≤ a+b+2*c) (loB : 9 ≤ a+c) :
    5 * subtotal K (Junction.bill L) ≤
      a * subtotal K (goldSeat L 1) + (3*b) * subtotal K (goldSeat L 3) +
      (4*c) * subtotal K (goldSeat L 4) := by
  have each (i) : subtotal K (tip L i) ≤ subtotal K (share L a b c i) := by
    apply along_closed cl i _ _ _ (fun x => line_cap L i x a b c lo5 lo4 loB)
    intro x u
    exact ite_eq_right (fun g => u (step_gold g).1)
  have cv (f : Fin d → Window d → Nat) : subtotal K (fun x => sumI fun i => f i x) =
      sumI fun i => subtotal K (f i) := by
    simp only [subtotal,←sumI_mul]
    exact census_sumI 1 1 (fun i x => K x * f i x)
  have m : subtotal K (fun x => 5 * Junction.bill L x) ≤
      subtotal K (fun x => sumI (fun i => tip L i x)) :=
    census_mono 1 1 (fun x => Nat.mul_le_mul_left (K x) (point_cap L x))
  rw [cv (tip L)] at m
  have f := Nat.le_trans m (sumI_mono each)
  rw [←cv (share L a b c)] at f
  simp only [share_total,subtotal,Nat.mul_add,Nat.mul_left_comm (K _) 5,
    Nat.mul_left_comm (K _) a,Nat.mul_left_comm (K _) (3*b),
    Nat.mul_left_comm (K _) (4*c),census_add,census_mul] at f
  exact f

theorem prism_seats (cl : ClosedOn L K) :
    subtotal K (Junction.bill L) ≤ 6 * subtotal K (goldSeat L 1) ∧
    5 * subtotal K (Junction.bill L) ≤
      36 * (subtotal K (goldSeat L 3) + subtotal K (goldSeat L 4)) := by
  have p := prism_local cl 30 0 0 (by decide) (by decide) (by decide)
  have q := prism_local cl 0 12 9 (by decide) (by decide) (by decide)
  omega

private theorem disjoint (w : Five L) (x : Window d) :
    goldSeat L 1 x + goldSeat L 3 x + goldSeat L 4 x +
      dark L x + Junction.large L x ≤ 1 := by
  have a : 18 < Junction.bill L x → crowd L x = 5 ∧ count L x = 2 := by
    intro e
    exact ⟨five w (Junction.large_full e).1,(Junction.branches (by omega : Junction.bill L x ≠ 0)).1.1⟩
  simp only [goldSeat,show (3:Nat) ≠ 1 by decide,show (4:Nat) ≠ 1 by decide,ite_true,
    ite_false,dark,Junction.large]
  by_cases e : 18 < Junction.bill L x
  · simp [e,(a e).1,(a e).2]
  rw [ite_eq_right e]
  split <;> split <;> split <;> split <;> omega

theorem prism_dark (_h : Double L) (w : Five L) :
    11 * census 1 1 (Junction.bill L) + 36 * census 1 1 (dark L) +
    36 * census 1 1 (Junction.large L) ≤ 36 * 4^d := by
  have a := prism_seats (L:=L) (K:=fun _ => 1) (by intro x i s u;rfl)
  have one (f : Window d → Nat) : subtotal (fun _ => 1) f = census 1 1 f := by
    simp only [subtotal,Nat.one_mul]
  simp only [one] at a
  have b := census_mono 1 1 (disjoint w)
  simp only [census_add,census_const,show 1+3*1=4 by rfl,Nat.mul_one] at b
  omega

theorem prism (h : Double L) (w : Five L) :
    11 * census 1 1 (Junction.bill L) ≤ 36 * 4^d := by
  have := prism_dark h w;omega

end Ternary.Vault
