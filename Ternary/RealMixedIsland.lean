import Ternary.RealMixedOrder
import Ternary.RealMixedSplit
import Ternary.TripodScreen

/-! The 183-box completion has a *genuine* deficient island. The
untrimmed large block is closed and beats even the q=11 budget without
a rebate from any positive window. No connectedness of the block is assumed. -/
namespace Ternary.Active.Refine.Foot.Mixed
open Lower Chart SupportCode

def region : Window 6 → Nat
  | (none,x) => mask (fun y => U y && mainPart y) x
  | (some _,_) => 0

private theorem odd_line (j : Fin 5) (x : Window 5) :
    field realCover j.succ (none,x) % 2 = 1 ↔ allAt j (count B) x = 6 := by
  have t := realLine j x
  have a (u) : (count B (put x j u) = 0 ∨ count B (put x j u) = 2) ∧
      2 * count B (put x j u) ≤ allAt j (count B) x :=
    ⟨zero_or_two _,doubled B j x u⟩
  have e := a none; have f := a (some 0); have g := a (some 1); have k := a (some 2)
  simp only [allAt,sum4,sum3] at *
  omega

private theorem region_unit (c : Window 6) : region c ≤ 1 := by
  rcases c with ⟨_|u,x⟩
  · simp [region,mask]; cases U x <;> cases mainPart x <;> decide
  exact Nat.zero_le _

private theorem inside (x : Window 5) (p : region (none,x) ≠ 0) : mask U x = 1 := by
  simp only [region,mask] at *
  cases h : U x <;> simp [h] at *

theorem region_closed : ClosedOn realCover region := by
  rintro ⟨u,x⟩ i a v
  cases i using Fin.cases with
  | zero =>
    have n : region (none,x) = 0 := by
      apply Classical.byContradiction; intro h
      obtain ⟨j,e⟩ := (exactMask x).mp (inside x h)
      have p : serves realCover 0 (none,x) := keep a none
      exact Nat.not_le_of_lt (realStrict j) (p.1.2 j.succ ((odd_line j x).mpr e))
    change region (v,x) = region (u,x)
    cases u <;> cases v <;> first | exact n | exact n.symm | rfl
  | succ j =>
    cases u with
    | some _ => rfl
    | none =>
      have e := (odd_line j x).mp a.1.1
      have l : U (put x j v) = true := by
        have k := ((wholeLine x j).mpr e).1 v
        simpa [mask] using k
      have n : U x = true := by simpa [mask] using member x j e
      change region (none,put x j v) = region (none,x)
      simp only [region,mask,l,n,main_closed x j v e]

private theorem late_ordinary (x : Window 5) (hx : mask U x = 1) (z : count B x = 0)
    (t : Late realCover (none,x)) : ordinary x = 1 := by
  unfold ordinary
  apply ite_eq_left; refine ⟨z,?_⟩
  apply Classical.byContradiction; intro no
  have old (j : Fin 5) : term realCover (none,x) j.succ % 2 =
      (if allAt j (count B) x = 6 then 1 else 0) % 2 := by
    have a := odd_line j x
    by_cases e : allAt j (count B) x = 6
    · have s : axis x j = none := Classical.byContradiction fun n => no ⟨j,e,n⟩
      change (if axis x j = none then field realCover j.succ (none,x) else 0) % 2 = _
      rw [ite_eq_left s,ite_eq_left e,a.mpr e]
    rw [ite_eq_right e]
    unfold term; split <;> omega
  have d : sumI (fun j : Fin 5 => term realCover (none,x) j.succ) % 2 = 1 := by
    rw [mod_sum old]
    have p : mask P x = 0 := by rw [count_eq,fast] at z; omega
    change degreeOf (count B) x % 2 = 1
    rw [(profile x).2 p,hx]
  have first : field realCover 0 (none,x) % 2 = 1 := by
    obtain ⟨i,_,_,j,odd,lt⟩ := t
    cases j using Fin.cases with
    | zero => exact odd
    | succ k =>
      cases i using Fin.cases with
      | zero => have := realStrict k; omega
      | succ l => have := realRank l k; omega
  have q : count realCover (none,x) % 4 + 2*carry realCover (none,x) = 2 :=
    carry_formula realDouble _
  have a : term realCover (none,x) 0 % 2 = 1 := first
  unfold carry at q
  rw [realStar,z,sumI,Nat.add_mod,a,d] at q
  exact absurd q (by decide)

noncomputable def charge (v : Window 6) := 11*count realCover v +
    9*(emptyAt realCover v * late realCover v)

theorem region_cost :
    census 1 1 region = 408 ∧ subtotal region (count realCover) = 384 ∧
      subtotal region charge ≤ 4386 := by
  have n : census 1 1 region = 408 := by
    rw [census]; simp only [region,Nat.one_mul,Nat.add_zero]; exact mainCounts.1
  have m : subtotal region (count realCover) = 384 := by
    rw [subtotal,census]
    simp only [region,Nat.one_mul,Nat.zero_mul,Nat.add_zero,realStar]
    have b := partMass mainPart
    rw [mainCounts.2] at b; exact b
  have r (x : Window 5) : region (none,x) *
      (emptyAt realCover (none,x) * late realCover (none,x)) ≤ ordinary x := by
    by_cases h : region (none,x) = 0
    · simp [h]
    by_cases z : count B x = 0
    · have k := region_unit (none,x)
      unfold late; split
      · rename_i e; rw [late_ordinary x (inside x h) z e]
        simp [emptyAt,realStar,z]; exact k
      simp
    simp [emptyAt,realStar,z]
  have t : subtotal region (fun x => emptyAt realCover x * late realCover x) ≤ 18 := by
    rw [subtotal,census]
    simp only [region,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    exact Nat.le_trans (census_mono 1 1 r) (Nat.le_of_eq ordinary_count)
  refine ⟨n,m,?_⟩
  unfold charge subtotal at *
  dsimp only at t
  simp only [Nat.mul_add,Nat.mul_left_comm (region _) 11,Nat.mul_left_comm (region _) 9,
    census_add,census_mul]
  omega

/-- Realizability of both strict tests in one genuine island, without
the global small-size premise. -/
theorem realIsland :
    ∃ K a i, Island realCover K a i ∧ (∀ x, K x ≤ region x) ∧
      sumI (component realCover i) = 5 ∧ Deficient realCover K ∧
      PartnerLate.Budget realCover K 11 := by
  classical
  have bad : census 1 1 (fun c => region c * charge c) <
      census 1 1 (fun c => 11 * region c) := by
    rw [census_mul,region_cost.1]
    exact Nat.lt_of_le_of_lt region_cost.2.2 (by decide)
  obtain ⟨F,b,cl,e,path⟩ := minimal _ _ bad realCover
  let K (x) := F x * region x
  have sub (x) : K x ≤ region x := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (region x) (b x)
  have bin (x) := Nat.le_trans (sub x) (region_unit x)
  have kept : ClosedOn realCover K := by
    intro c i h u
    unfold K; rw [cl c i h u,region_closed c i h u]
  have u : subtotal K charge < 11*census 1 1 K := by
    simp only [Nat.mul_left_comm (F _) 11,←Nat.mul_assoc (F _) (region _),census_mul] at e
    exact e
  have t : 11 * subtotal K (count realCover) +
      9 * subtotal K (fun x => emptyAt realCover x * late realCover x) < 11*census 1 1 K := by
    unfold subtotal at *
    unfold charge at u
    simp only [Nat.mul_add,Nat.mul_left_comm (K _) 11,Nat.mul_left_comm (K _) 9,
      census_add,census_mul] at u
    exact u
  have loss : subtotal K (count realCover) < census 1 1 K := by omega
  have budget : PartnerLate.Budget realCover K 11 := Nat.lt_of_lt_of_le t (Nat.le_add_right _ _)
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count realCover a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss; apply census_mono; intro v
    by_cases nz : K v = 0
    · simp [nz]
    have p : count realCover v ≠ 0 := fun hz => no ⟨v,nz,hz⟩
    exact Nat.le_mul_of_pos_right _ (by omega)
  have reach (c) (p : K c ≠ 0) : Walk realCover a c := by
    apply path a c
    · exact fun n => ha (by simp [K,n])
    exact fun n => p (by simp [K,n])
  have r : region a ≠ 0 := by have := sub a; omega
  rcases a with ⟨_|v,x⟩
  · obtain ⟨j,w⟩ := (exactMask x).mp (inside x r)
    have hj : serves realCover j.succ (none,x) := by
      refine ⟨⟨(odd_line j x).mpr w,?_⟩,?_⟩
      · intro i _
        cases i using Fin.cases with
        | zero => exact Nat.le_of_lt (realStrict j)
        | succ k => exact Nat.le_of_eq (realRank j k)
      · exact ⟨axis (α:=Cut) (n:=6) (none,x) j.succ,(congrArg (count realCover) (put_back (d:=6) (none,x) j.succ)).trans z⟩
    have fix (v) (hv : K v ≠ 0) := (fixed_outside hj (reach v hv)).1
    refine ⟨K,(none,x),j.succ,⟨bin,kept,by have := bin (none,x); omega,z,hj,reach,fix,
      size_bound _ _ _ bin fix⟩,sub,Nat.le_antisymm (realFive _) ?_,loss,budget⟩
    have lower : 5 ≤ sumI (fun k : Fin 5 => component realCover j.succ k.succ) := by
      have f (k : Fin 5) : 1 ≤ component realCover j.succ k.succ := by
        simp [component,same_component (realRank j k)]
      exact sumI_mono (f:=fun _ => 1) f
    rw [sumI]; omega
  exact False.elim (r rfl)

private theorem pref_bound (D : List (Box 5)) (J : Window 6 → Nat) (le : ∀ c, J c ≤ region c) :
    total (completion D) (used J) ≤ D.length := by
  have off (t : Fin 3) (b : Box 5) : used J (.omitOne t,b) = 0 := by
    unfold used
    apply ite_eq_left
    apply Classical.byContradiction; intro n
    obtain ⟨⟨_|v,x⟩,nz,hit⟩ := witness J _ n
    · change overlap none (.omitOne t) * vol x b % 2 ≠ 0 at hit
      have e (s : Fin 3) : overlap none (.omitOne s) = 2 := by revert s; decide
      rw [e,Nat.mul_mod] at hit; omega
    exact nz (Nat.eq_zero_of_le_zero (le (some v,x)))
  have drop (t : Fin 3) (A : List (Box 5)) : total (slab (.omitOne t) A) (used J) = 0 := by
    induction A with
    | nil => rfl
    | cons b l ih =>
      change used J (.omitOne t,b) + total (slab (.omitOne t) l) (used J) = 0
      rw [off,ih]
  have first : total (slab (.one 0) D) (used J) ≤ D.length := by
    have a := total_le (slab (.one 0) D) (used J) (fun _ => 1)
      (fun b _ => by unfold used; split <;> omega)
    have len : (slab (.one 0) D).length = D.length :=
      List.length_map (fun b => (Side.one 0,b))
    rw [total_const,len,Nat.one_mul] at a
    exact a
  have app (A D : List (Box 6)) :
      total (A++D) (used J) = total A (used J) + total D (used J) := by
    simp only [total,List.map_append,List.sum_append]
  simp only [completion,app,drop,Nat.add_zero]; exact first

/-- A real island can pass the suffix test AND contain a genuine pruned
core giving an accepted trial with at most fifteen types. -/
theorem realCore :
    ∃ K a i, Island realCover K a i ∧ sumI (component realCover i) = 5 ∧
      Deficient realCover K ∧ PartnerLate.Budget realCover K 11 ∧
      ∃ J M, (∀ c, J c ≤ K c) ∧ Runs realCover J M ∧
        Deficient realCover J ∧ Irreducible realCover J ∧
        ∃ A G, rangeScreen A G = true ∧ A.Nodup ∧
          A.length = total realCover (used J) ∧ 9 ≤ A.length ∧ A.length ≤ 15 ∧
          census 1 1 (mask G) = census 1 1 J ∧ 197 ≤ census 1 1 J ∧ census 1 1 J ≤ 407 := by
  obtain ⟨K,a,i,S,sub,five,d,b⟩ := realIsland
  obtain ⟨J,M,inK,r,p,g⟩ := prune realDouble S.binary S.closed d
  obtain ⟨A,Q,t,v,e⟩ := reduce realDouble realFive S five inK r p g
  have lo := (Extra.core_size realDouble r p).2.2
  have le (x) := Nat.le_trans (inK x) (sub x)
  have lim := census_mono 1 1 le
  rw [region_cost.1] at lim
  have q := t.unit
  have m := t.totals.1
  have n : 98 ≤ subtotal Q (occupied A) := by omega
  let G (x) := decide (Q x = 1)
  have eq : mask G = Q := by
    funext x
    by_cases k : Q x = 1
    · simp [mask,G,k]
    simp [mask,G,show Q x = 0 by have := t.binary x; omega]
  have bound := pref_bound B J le
  rw [length] at bound
  refine ⟨K,a,i,S,five,d,b,J,M,inK,r,p,g,A,G,?_,distinct t,e,nine t (by omega),
    Nat.le_trans (Nat.le_of_eq e) bound,by rw [eq,v],lo,by omega⟩
  rw [range_iff,eq]; exact ⟨t,n⟩

end Ternary.Active.Refine.Foot.Mixed
