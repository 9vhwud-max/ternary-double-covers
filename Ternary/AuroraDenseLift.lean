import Ternary.AuroraDenseMask

/-! Rounded terminal prices, paid separately by every simultaneous letter slice. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}

variable {L : List (Box d)} {M : Fin d → Prop} {k : Nat} {one : Bool}

theorem cost_lift (price : Nat → Nat)
    (ok : ∀ {t} {A : List (Box t)}, Double A → (∀ i, sumI (component A i) ≤ k) →
      (one = true → UniqueFive A) → price t ≤ A.length)
    (h : Double L) (f : Fit L M k one) :
    3^size M * price (d-size M) ≤ total L (cost M) := by
  induction d with
  | zero =>
    have a := ok h (fun i => Fin.elim0 i) (fun _ i => Fin.elim0 i)
    have v : cost M = fun _ => 1 := by funext x;rfl
    rw [v,total_const,Nat.one_mul,show size M = 0 by rfl,Nat.pow_zero,Nat.one_mul];exact a
  | succ n ih =>
    by_cases e : ∃ i, M i
    · obtain ⟨i,m⟩ := e
      have a (x) := ih (restrict_double h i x) (fit_step f m x)
      rw [cost_split m,size_skip m,Nat.succ_sub_succ_eq_sub,Nat.pow_succ,Nat.mul_right_comm]
      have := a 0;have := a 1;have := a 2
      omega
    have q (i) : ¬ M i := fun p => e ⟨i,p⟩
    have t (i) : left L M i = component L i := by funext j;simp [left,q]
    have u (i) : sumI (component L i) ≤ k := by rw [←t];exact f.cap i (q i)
    have z (p : one = true) : UniqueFive L := by
      intro i j a b;rw [←t] at a b
      rw [←t i,←t j];exact f.unique p i j (q i) (q j) a b
    have v : cost M = fun _ => 1 := by funext x;simp [cost,exponent,q,sumI_zero]
    rw [v,total_const]
    simpa [size,q,sumI_zero] using ok h u z

theorem strict_four (h : Double L) (c : ∀ i, sumI (component L i) ≤ 4) : 2^d < L.length := by
  apply Nat.lt_of_not_ge
  intro bad
  obtain ⟨_,_,i,_,_,t,_⟩ := Front.witness h (fun i => Nat.le_trans (c i) (by decide)) bad
  have := c i;omega

theorem cut_four (h : Double L) (f : Fit L M 4 false) :
    3^size M * (2^(d-size M)+1) ≤ total L (cost M) :=
  cost_lift (fun t => 2^t+1) (fun h c _ => strict_four h c) h f

theorem cut_five (h : Double L) (f : Fit L M 5 false) :
    3^size M * (214*2^(d-size M)/235+1) ≤ total L (cost M) :=
  cost_lift (fun t => 214*2^t/235+1) (fun h c _ =>
    Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0<235)).mpr
      (by rw [Nat.mul_comm _ 235];exact SurgeT.Pair.ratio h c))) h f

theorem cut_unique (h : Double L) (f : Fit L M 5 true) :
    3^size M * (353*2^(d-size M)/384+1) ≤ total L (cost M) :=
  cost_lift (fun t => 353*2^t/384+1) (fun h c u =>
    Nat.succ_le_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0<384)).mpr
      (by rw [Nat.mul_comm _ 384];exact Surge.odd_ratio h c (u rfl)))) h f

theorem cut_small (h : Double L) (f : Fit L M (k+1) false) :
    3^size M * ((9*2^(d-size M) + (5+k))/(6+k)) ≤ total L (cost M) := by
  apply cost_lift (fun t => (9*2^t + (5+k))/(6+k)) _ h f
  intro t A b c _
  have e := scc_bound b c
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 6+k)).mpr
  rw [Nat.mul_comm A.length.succ (6+k),Nat.mul_succ];omega

end Ternary.AuroraDense
