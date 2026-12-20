import Ternary.StreamPeak
import Ternary.CarrierSupport

/-! A window test on actual pairs. For light windows, coincident sides
are never charged. No restrictions on rank-locality of the activity bits. -/
namespace Ternary.Active.Refine.Stream
open Lower Chart SupportCode
open scoped Classical
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {r n : Nat}

open Foot.Offset.Carrier
variable {b c : Box d} {h : Nat}

private theorem no_two (f : Cut → Nat) (cap : ∀ u, 2*f u ≤ sum4 f ∧ f u % 2 = 0)
    (mod : sum4 f % 4 = 2) (a b : Cut) (ha : f a = 0) (hb : f b = 0) : a = b := by
  have := cap none; have := cap (some 0); have := cap (some 1); have := cap (some 2)
  have cuts (u : Cut) : u=none ∨ u=some 0 ∨ u=some 1 ∨ u=some 2 := by
    cases u with
    | none => simp
    | some q => simp; omega
  simp only [sum4,sum3] at *
  rcases cuts a with rfl|rfl|rfl|rfl <;> rcases cuts b with rfl|rfl|rfl|rfl <;> first | rfl | omega

theorem split_marks (h : Double L) (a : Uses L r i x) (p : count L x ≠ 0) :
    ∃ b ∈ L, ∃ c ∈ L, oddHit x b = 1 ∧ oddHit x c = 1 ∧ axis b i ≠ axis c i := by
  obtain ⟨b,m,hb⟩ : ∃ b ∈ L, oddHit x b = 1 := by
    apply Classical.byContradiction; intro no
    have q : count L x ≤ total L (fun _ => 0) := by
      apply total_le; intro b m
      have z : oddHit x b ≠ 1 := fun e => no ⟨b,m,e⟩
      unfold oddHit at *; omega
    rw [total_const] at q; omega
  apply Classical.byContradiction; intro no
  have same (c) (n : c ∈ L) (hc : oddHit x c = 1) : axis b i = axis c i :=
    Classical.byContradiction (fun ne => no ⟨b,m,c,n,hb,hc,ne⟩)
  obtain ⟨R,f⟩ := Foot.remove_hits L b x i hb same
  have e := Corner.odd_parity x b i
  have even := (on_line h i x (axis x i)).2
  rw [put_back] at even
  have cap (u) : 2*count R (put x i u) ≤ allAt i (count R) x ∧ count R (put x i u) % 2 = 0 := by
    have g := (on_line h i x u).2
    rw [f,Nat.add_mod,Nat.mul_mod,even,Nat.zero_mul] at g
    exact ⟨Foot.doubled R i x u,by omega⟩
  have line := Corner.line_mod h x i
  rw [a.2.1] at line
  have rem : allAt i (count R) x % 4 = 2 := by
    have row : allAt i (count L) x =
        count L x * allAt i (fun y => oddHit y b) x + allAt i (count R) x := by
      simp only [allAt,sum4,sum3,f,Nat.mul_add]
      ac_rfl
    obtain ⟨q,hq⟩ := Nat.dvd_of_mod_eq_zero even
    obtain ⟨t,ht⟩ := Nat.dvd_of_mod_eq_zero e
    rw [row,hq,ht,show 2*q*(2*t)=4*(q*t) by rw [show 4=2*2 by decide]; ac_rfl] at line
    omega
  obtain ⟨v,z⟩ := a.2.2
  have old : count R (put x i (axis x i)) = 0 := by
    have q := f (axis x i); rw [put_back,hb,Nat.mul_one] at q; rw [put_back]; omega
  have new : count R (put x i v) = 0 := by rw [f] at z; omega
  have eq := no_two (fun u => count R (put x i u)) cap rem _ _ old new
  rw [←eq,put_back] at z; contradiction


theorem separated (cov : Double L) (p : Uses L r i x) (e : atPoint L x = [b,c]) :
    axis b i ≠ axis c i := by
  have z : count L x = 2 := by rw [←point_size,e]; rfl
  obtain ⟨t,a,u,d,f,g,n⟩ := split_marks cov p (by omega)
  have v := Foot.Offset.Carrier.marked.mpr ⟨a,f⟩
  have w := Foot.Offset.Carrier.marked.mpr ⟨d,g⟩
  simp only [e,List.mem_cons] at v w
  grind

theorem mark_count (L : List (Box d)) (x : Window d) (i : Fin d) :
    pairMarks L i x = total (atPoint L x) (fun t => isPair (axis t i)) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    unfold pairMarks atPoint at *
    by_cases p : oddHit x t = 1
    · simp [p,ih]
    have n : oddHit x t = 0 := by unfold oddHit at *; omega
    simp [n,ih]

noncomputable def ends (L : List (Box d)) (r : Nat) (b c : Box d) (i : Fin d) :=
  if rank L i = r ∧ axis b i ≠ axis c i then isPair (axis b i) + isPair (axis c i) else 0

theorem two_carriers (cov : Double L) (e : atPoint L x = [b,c]) (r : Nat) :
    pressure L r x ≤ sumI (ends L r b c) := by
  apply sumI_mono; intro i
  by_cases p : Uses L r i x
  · simp [bill,p,paid,mark_count,e,ends,p.1,separated cov p e]
    omega
  simp [bill,p]

theorem funded (cov : Double L) (lo : 3 ≤ h) (hi : h ≤ 9)
    (cap : ∀ i, sumI (component L i) ≤ h)
    (E : Window d → Nat)
    (support : ∀ x b c, atPoint L x = [b,c] → ∀ r, sumI (ends L r b c) ≤ 6 + E x)
    (reserve : census 1 1 E ≤ (18-2*h) * census 1 1 (heavy L) + 6 * census 1 1 (idle L)) :
    2^d ≤ L.length := by
  have q : Peak L E := by
    intro r x n
    obtain ⟨b,c,e⟩ := two n
    exact Nat.le_trans (two_carriers cov e r) (support x b c e r)
  have t := pooled cov lo hi cap q
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]; omega

theorem shared_six (cov : Double L)
    (cap : ∀ i, sumI (component L i) ≤ 9)
    (support : ∀ x b c, atPoint L x = [b,c] → ∀ r, sumI (ends L r b c) ≤ 6) :
    2^d ≤ L.length := by
  refine funded cov (by decide : 3 ≤ 9) (by decide) cap (fun _ => 0)
    (fun x b c e => support x b c e) ?_
  rw [census_const,Nat.zero_mul]; exact Nat.zero_le _

noncomputable def load (L : List (Box d)) (r : Nat) (b : Box d) :=
  sumI (fun i => if rank L i = r then isPair (axis b i) else 0)

theorem physical (L : List (Box d)) (r : Nat) (x : Window d) :
    pressure L r x ≤ total L (fun b => oddHit x b * load L r b) := by
  unfold load pressure
  simp only [←sumI_mul]
  rw [←sumI_swap L (fun i b => oddHit x b * (if rank L i = r then isPair (axis b i) else 0))]
  apply sumI_mono; intro i
  by_cases p : Uses L r i x
  · rw [bill,ite_eq_left p]
    simp only [ite_eq_left p.1,Nat.mul_comm (oddHit x _)]
    exact Nat.min_le_right _ _
  simp [bill,p]

theorem box_excess (cov : Double L) (F : Box d → Nat)
    (cap : ∀ b ∈ L, ∀ r, load L r b ≤ 3 + F b) :
    6 * 2^d ≤ 6 * L.length + total L F := by
  let extra x := total L (fun b => oddHit x b * F b)
  let B x := 3 * count L x + extra x
  have b : Budget L B := by
    apply test
    · intro x nz
      have a : count L x % 4 + 2 * carry L x = 2 := carry_formula cov x
      unfold B; omega
    intro r x
    apply Nat.le_trans (physical L r x)
    have e := total_le L _ _ (fun t m => Nat.mul_le_mul_left (oddHit x t) (cap t m r))
    simpa only [Nat.mul_add,Nat.mul_comm _ 3,total_plus,total_scale,B,count,extra] using e
  have a := global cov b
  unfold B extra at a
  rw [census_add,census_mul,census_count,census_total 1 1 L (fun x t => oddHit x t * F t)] at a
  have t (b : Box d) : census 1 1 (fun x => oddHit x b * F b) = 2^d * F b := by
    simp only [Nat.mul_comm _ (F b),census_mul,odd_count]
  simp only [t,total_scale] at a
  obtain ⟨u,v⟩ := Dispatch.mass cov
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm _ 6,Nat.mul_left_comm (2^d) 6,
    ←Nat.mul_pow,show 2*2=4 by decide]
  omega

theorem three_per_box (cov : Double L)
    (cap : ∀ b ∈ L, ∀ r, load L r b ≤ 3) : 2^d ≤ L.length := by
  have e := box_excess cov (fun _ => 0) cap
  rw [total_const] at e; omega

end Ternary.Active.Refine.Stream
