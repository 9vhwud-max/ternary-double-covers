import Ternary.SurgePay

namespace Ternary.Surge
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d}
set_option maxHeartbeats 1000000

def UniqueFive (L : List (Box d)) :=
  ∀ i j, sumI (component L i) = 5 → sumI (component L j) = 5 → component L i = component L j

private theorem combine {k : Fin d} (a : Path L i j) (b : Path L j k) : Path L i k := by
  induction b with
  | nil => exact a
  | step _ e ih => exact .step ih e

theorem uniqueFive (L : List (Box d)) (low : d ≤ 9) : UniqueFive L := by
  intro i j h t
  obtain ⟨k,u,v⟩ : ∃ k, component L i k = 1 ∧ component L j k = 1 := by
    apply Classical.byContradiction;intro no
    have a (k) : component L i k + component L j k ≤ 1 := by
      have n := fun z => no ⟨k,z⟩
      unfold component at n ⊢;split <;> split <;> try omega
      exact False.elim (n ⟨ite_eq_left (by assumption),ite_eq_left (by assumption)⟩)
    have ones (d : Nat) : sumI (fun _ : Fin d => 1) = d := by
      induction d with
      | zero => rfl
      | succ d ih => rw [sumI,ih];omega
    have := sumI_mono a
    rw [sumI_add,h,t,ones] at this;omega
  unfold component at u v
  have a : Path L i k ∧ Path L k i := by split at u <;> grind
  have b : Path L j k ∧ Path L k j := by split at v <;> grind
  have ij := combine a.1 b.2
  have ji := combine b.1 a.2
  funext l
  have r : (Path L i l ∧ Path L l i) ↔ (Path L j l ∧ Path L l j) :=
    ⟨fun s => ⟨combine ji s.1,combine s.2 ij⟩,fun s => ⟨combine ij s.1,combine s.2 ji⟩⟩
  simp [component,r]

private def Plain (M : Fin d → Nat) (x : Window d) :=
  ∀ j, M j = 1 → axis x j ≠ none

private noncomputable def ordinary (M : Fin d → Nat) (x : Window d) :=
  if Plain M x then 1 else 0

private theorem volume (M : Fin d → Nat) (bits : ∀ i, M i ≤ 1) :
    4^sumI M * census 1 1 (ordinary M) = 3^sumI M * 4^d := by
  induction d with
  | zero =>
    have a : Plain M () := fun k => Fin.elim0 k
    simp [ordinary,census,a,sumI]
  | succ n ih =>
    let A := fun i : Fin n => M i.succ
    have t := ih A (fun j => bits j.succ)
    have e (u : Cut) (x : Window n) :
        ordinary M (u,x) = if M 0 = 1 ∧ u=none then 0 else ordinary A x := by
      have q : Plain M (u,x) ↔ ¬ (M 0 = 1 ∧ u=none) ∧ Plain A x := by
        constructor
        · intro p;exact ⟨fun z => p 0 z.1 z.2,fun k => p k.succ⟩
        intro p k
        cases k using Fin.cases with
        | zero => exact fun s w => p.1 ⟨s,w⟩
        | succ j => exact p.2 j
      unfold ordinary;rw [q];split <;> split <;> grind
    have row (x : Window n) : 1*ordinary M (none,x) + 1*(ordinary M (some 0,x) +
        ordinary M (some 1,x) + ordinary M (some 2,x)) =
        (if M 0 = 1 then 3 else 4) * ordinary A x := by
      by_cases h : M 0=1 <;> simp [e,h] <;> omega
    rw [census]
    simp only [row,census_mul]
    change 4^(M 0 + sumI A) * _ = 3^(M 0 + sumI A) * 4^(n+1)
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_succ 4 n]
    have l := bits 0
    rcases (show M 0 = 0 ∨ M 0 = 1 by omega) with r|r <;>
      simp [r,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at t ⊢ <;> omega

private theorem fiveGold (w : Five L) (g : Gold L i x) : sumI (component L i) = 5 := by
  obtain ⟨u,s⟩ := g.2
  have := joint_count s.1.1
  have := s.1.2.2.1
  have := s.1.2.2.2.1
  have := w i
  omega

theorem ordinary_cap (w : Five L) (q : UniqueFive L) :
    1024 * census 1 1 (bright L) ≤ 243 * 4^d := by
  by_cases yes : ∃ i, sumI (component L i) = 5
  case neg =>
    have z : bright L = fun _ => 0 := by
      funext x; apply ite_eq_right
      rintro ⟨_,_,i,g,_⟩
      exact yes ⟨i,fiveGold w g⟩
    rw [z,census_const];simp
  obtain ⟨i,s⟩ := yes
  have u (x) : bright L x ≤ ordinary (component L i) x := by
    unfold bright;split
    · rename_i a
      obtain ⟨n,_,j,g,c⟩ := a
      have v : Plain (component L i) x := by
        rw [q i j s (fiveGold w g)]
        intro k v
        by_cases e : j=k
        · subst k;intro z
          have t := (step_gold g).2
          rw [←z,put_back] at t;omega
        exact c k e v
      simp [ordinary,v]
    exact Nat.zero_le _
  have b := census_mono 1 1 u
  have a := volume (component L i) (by intro j;unfold component;split <;> decide)
  rw [s] at a;omega

theorem ceiling (h : Double L) (w : Five L) (q : UniqueFive L) :
    5120 * census 1 1 (Junction.bill L) + 15360 * census 1 1 (dark L) +
      15360 * census 1 1 (Junction.large L) ≤ 16089 * 4^d := by
  have := price h w
  have := ordinary_cap w q
  omega

theorem ratio (h : Double L) (w : Five L) (q : UniqueFive L) :
    56077 * 2^d < 61440 * L.length := by
  have := ceiling h w q
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 56077,Nat.mul_left_comm _ 61440,
    ←Nat.mul_pow,show 2*2=4 by rfl]
  omega

theorem low (h : Double L) (w : Five L) (e : d ≤ 9) :
    56077 * 2^d < 61440 * L.length := ratio h w (uniqueFive L e)

theorem budget (h : Double L) (w : Five L) (q : UniqueFive L)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (cover : 5363 * 4^d + 97280 * Prism.chosen g ≤
      97280 * census 1 1 (Prism.seen g) + 35840 * census 1 1 (residue L) +
      5120 * census 1 1 (Junction.large L)) :
    2^d < L.length := by
  have := ordinary_cap w q
  apply strict h w ok
  omega

private theorem parity_count (M : Fin d → Nat) (bits : ∀ j, M j ≤ 1) :
    2^(sumI M) * (2 * census 1 1 (parity M)) + 4^d = 2^(sumI M) * 4^d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    let A := fun i : Fin n => M i.succ
    have h := ih A (fun j => bits _)
    have row (u : Fin 3) (x : Window n) : parity M (some u,x) = parity A x := by
      change (0 + sumI (fun j => if axis x j = none then A j else 0)) % 2 = _
      rw [Nat.zero_add];rfl
    have star (x : Window n) : parity M (none,x) =
        (M 0 + sumI (fun j => if axis x j = none then A j else 0)) % 2 := rfl
    have u : sumI M = M 0 + sumI A := rfl
    rw [u,Nat.pow_add,Nat.pow_succ 4 n,census]
    simp only [Nat.one_mul,row,census_add]
    rcases (show M 0 = 0 ∨ M 0 = 1 by have := bits 0;omega) with m|m
    · have z (x : Window n) : parity M (none,x) = parity A x := by
        rw [star,m,Nat.zero_add];rfl
      have ee : 2^sumI A * census 1 1 (fun x => parity A x) =
        2^sumI A * census 1 1 (parity A) := rfl
      simp only [z,m,show 2^0=1 by rfl,Nat.one_mul,Nat.mul_add,
        Nat.mul_left_comm (2^sumI A) 2,Nat.mul_comm (4^n) 4,
        Nat.mul_left_comm (2^sumI A) 4] at h ⊢
      omega
    have z (x : Window n) : parity M (none,x) + parity A x = 1 := by
      rw [star,m];unfold parity;omega
    have e := congrArg (census 1 1) (funext z)
    rw [census_add,census_const,show 1+3*1=4 by rfl,Nat.one_mul] at e
    have a := congrArg (fun k => 2^sumI A * k) e
    rw [Nat.mul_add] at a
    rw [m]
    simp only [Nat.pow_one,Nat.mul_assoc,Nat.mul_add,Nat.mul_left_comm (2^sumI A) 2,
      Nat.mul_comm (4^n) 4,Nat.mul_left_comm (2^sumI A) 4] at h ⊢
    omega

theorem odd_cap (h : Double L) (w : Five L) (q : UniqueFive L) :
    32 * census 1 1 (Junction.bill L) ≤ 93 * 4^d := by
  by_cases yes : ∃ i, sumI (component L i) = 5
  case neg =>
    have z : Vault.goldSeat L 1 = fun _ => 0 := by
      funext x;apply ite_eq_right;rintro ⟨_,_,i,g⟩;exact yes ⟨i,fiveGold w g⟩
    have p := (Vault.prism_seats (L:=L) (K:=fun _ => 1) (by intro x i s u;rfl)).1
    have one (f : Window d → Nat) : subtotal (fun _ => 1) f = census 1 1 f := by
      simp only [subtotal,Nat.one_mul]
    rw [z,one,one,census_const,Nat.zero_mul] at p;omega
  obtain ⟨i,s⟩ := yes
  have p := parity_pay h w (component L i) (fun _ j g => q j i (fiveGold w g) s)
  have a := parity_count (component L i) (by intro j;unfold component;split <;> decide)
  rw [s] at a;omega

theorem odd_ratio (h : Double L) (w : Five L) (q : UniqueFive L) :
    353 * 2^d < 384 * L.length := by
  have := odd_cap h w q
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_left_comm _ 353,Nat.mul_left_comm _ 384,
    ←Nat.mul_pow,show 2*2=4 by rfl]
  omega

theorem odd_strict (h : Double L) (w : Five L) (q : UniqueFive L)
    {g : Fin d → Window d → Nat} (ok : ∀ i x, g i x ≤ Prism.source L i x)
    (cover : 31 * 4^d + 576 * Prism.chosen g ≤
      576 * census 1 1 (Prism.seen g) + 224 * census 1 1 (residue L)) :
    2^d < L.length := by
  have := odd_cap h w q
  have := Prism.union h ok
  have := reserve h w
  have := compulsory h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [←Nat.mul_pow,show 2*2=4 by rfl];omega

theorem odd_low (h : Double L) (w : Five L) (e : d ≤ 9) :
    353 * 2^d < 384 * L.length := odd_ratio h w (uniqueFive L e)

theorem six {A : List (Box 6)} (h : Double A) (w : Five A) :
    census 1 1 (Junction.bill A) ≤ 11904 := by
  have := odd_cap h w (uniqueFive A (by decide));omega

end Ternary.Surge
