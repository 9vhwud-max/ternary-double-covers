import Ternary.LeakJoint
import Ternary.BlockTheorem

/-! Parts of size at most seven. Locality is imposed on the activity
signature, not on the individual fields or the directed graph. -/
namespace Ternary.Active.Refine.Cascade.Leak
open Lower Chart Outer Block
open scoped Classical
variable {d n : Nat} {L : List (Box d)} {c : Fin d → Fin n}

noncomputable def leakage (L : List (Box d)) (c : Fin d → Fin n) :=
  sumI fun k => subtotal (fun x => chosen (sig L c x) k)
    (miss L (piece c k) (rest c k))

/-- Bound independent of how the distinguished active part is chosen. -/
noncomputable def potential (L : List (Box d)) (c : Fin d → Fin n) (x : Window d) :=
  if ∃ k, active L (piece c k) x = 1 ∧ active L (rest c k) x = 1 ∧
    miss L (piece c k) (rest c k) x = 1 then 1 else 0

theorem controlled (L : List (Box d)) (c : Fin d → Fin n) :
    leakage L c ≤ census 1 1 (potential L c) := by
  unfold leakage subtotal
  rw [←census_sumI 1 1 (fun k x => chosen (sig L c x) k * miss L (piece c k) (rest c k) x)]
  apply census_mono
  intro x
  have e (k) : chosen (sig L c x) k * miss L (piece c k) (rest c k) x ≤
      potential L c x * chosen (sig L c x) k := by
    by_cases z : chosen (sig L c x) k = 0
    · simp [z]
    obtain ⟨a,b⟩ := chosen_pair _ _ _ _ z
    rw [Nat.mul_comm (potential _ _ _)]
    apply Nat.mul_le_mul_left
    by_cases p : miss L (piece c k) (rest c k) x = 1
    · exact Nat.le_of_eq (p.trans (ite_eq_left (show ∃ k, active L (piece c k) x = 1 ∧
        active L (rest c k) x = 1 ∧ miss L (piece c k) (rest c k) x = 1 from ⟨k,a,b,p⟩)).symm)
    unfold miss at p ⊢; split
    · rename_i y; exact False.elim (p (ite_eq_left y))
    exact Nat.zero_le _
  have u := sumI_mono e
  rw [sumI_mul,chosen_sum] at u
  exact Nat.le_trans u (by unfold manyOn; split <;> simp)

theorem no_split_loss (sp : Block.Split L c) : leakage L c = 0 := by
  have p (x) : potential L c x = 0 := by
    apply ite_eq_right
    rintro ⟨k,a,b,e⟩
    have s : QuietCut L (piece c k) := by
      intro i j m z
      exact ⟨fun h => z ((sp _ _ h).symm.trans m),fun h => z ((sp _ _ h).trans m)⟩
    exact (show 1 ≠ (0:Nat) by decide) (e.symm.trans (quiet_zero s (fun _ f => f) a b))
  have := controlled L c
  rw [funext p,census_const,Nat.zero_mul] at this
  omega

abbrev PartWidth (L : List (Box d)) (c : Fin d → Fin n) :=
  ∀ k, Width L (piece c k) 5

abbrev RestWidth (L : List (Box d)) (c : Fin d → Fin n) :=
  ∀ k, Width L (rest c k) 5

theorem width_by_size (L : List (Box d)) (sz : ∀ k, size (rest c k) ≤ 5) :
    PartWidth L c := by
  intro k i a
  have b := inside_bound (L:=L) (A:=rest c k) rfl i
    (show ¬rest c k i by unfold rest; exact fun z => z a)
  have eq : (fun j => ¬rest c k j) = piece c k := by
    funext j; simp [rest,piece]
  rw [eq] at b; exact Nat.le_trans b (sz k)

theorem piece_solo (cov : Double L) (w : PartWidth L c) (loc : LocalBits L c) (k : Fin n) :
    10 * V L c (solo k) ≤ 11 * N L c (solo k) := by
  apply Outer.local_five cov (w k)
  · intro x p _
    have h := sig_le L c x k
    have s : sig L c x k = 1 := by unfold solo at p; split at p <;> omega
    exact (sig_off L c x k).mp s
  intro i x f u; simp only [sig_move loc f.1.2.1 u]

theorem piece_residual (cov : Double L) (w : PartWidth L c) (loc : LocalBits L c) (k : Fin n) :
    10 * V L c (residual k) ≤ 11 * N L c (residual k) := by
  let U (j : Fin n) (x : Window d) := if j=k then 0 else solo j (sig L c x)
  have e (x) : sumI (fun j => U j x) = residual k (sig L c x) := by
    have f (j) : U j x + solo k (sig L c x) * (if j=k then 1 else 0) = solo j (sig L c x) := by
      by_cases p : j=k <;> simp [U,p]
    have a := congrArg sumI (funext f)
    rw [sumI_add,sumI_mul,sumI_delta,Nat.mul_one] at a
    have b : sumI (fun j => solo j (sig L c x)) = one (sig L c x) := by
      unfold solo one; split
      · next q => exact q
      exact sumI_zero _
    rw [b] at a; unfold residual; omega
  have per (j) : 10*census 1 1 (U j) ≤ 11*subtotal (U j) (count L) := by
    by_cases p : j=k
    · simp [U,p,subtotal,census_const]
    simpa only [U,ite_eq_right p,V,N] using piece_solo cov w loc j
  have t := sumI_mono per
  unfold subtotal at t
  rw [sumI_mul,sumI_mul,←census_sumI 1 1 U,←census_sumI 1 1 (fun j x => U j x * count L x)] at t
  simp only [Nat.mul_comm _ (count L _),sumI_mul,e] at t
  simpa only [V,N,subtotal,Nat.mul_comm _ (count L _)] using t

theorem settle (cov : Double L) (pos : 0 < n) (w : PartWidth L c)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7) {E : Nat}
    (m : 622*V L c manyOn ≤ 605*N L c manyOn + 132*E) :
    3038*4^d ≤ 3025*(2^d * L.length) + 660*E := by
  obtain ⟨k,cap⟩ := pivotal loc pos
  obtain ⟨v,b,p,q⟩ := volumes L c k
  have r := piece_residual cov w loc k
  have i := idle_price cov c
  have t := piece_solo cov w loc k
  have f := seven_price cov loc (sz k)
  omega

theorem cut_price (cov : Double L) (w : PartWidth L c) (wr : RestWidth L c) (loc : LocalBits L c) :
    622*V L c manyOn ≤ 605*N L c manyOn + 132*leakage L c := by
  let f (k) (x) := chosen (sig L c x) k
  let loss (k) := miss L (piece c k) (rest c k)
  have p (k : Fin n) : 622*census 1 1 (f k) ≤
      605*subtotal (f k) (count L) + 132*subtotal (f k) (loss k) := by
    apply Leak.joint cov (w k) (wr k)
    · exact fun _ e => e
    · exact fun _ _ a u => by simp only [f,sig_move loc a.2.1 u]
    · exact fun _ _ a u => by simp only [f,sig_move loc a.2.1 u]
    · exact fun x a => (chosen_pair _ _ _ x a).1
  have u := sumI_mono p
  rw [sumI_mul,sumI_add,sumI_mul,sumI_mul] at u
  have v : sumI (fun k => census 1 1 (f k)) = V L c manyOn := by
    rw [←census_sumI 1 1 f]
    simp only [V,f,chosen_sum]
  have m : sumI (fun k => subtotal (f k) (count L)) = N L c manyOn := by
    unfold subtotal
    rw [←census_sumI 1 1 (fun k x => f k x * count L x)]
    simp only [N,subtotal,f,Nat.mul_comm _ (count L _),sumI_mul,chosen_sum]
  rw [v,m] at u
  exact u

theorem together (cov : Double L) (w : Five L) (loc : LocalBits L c) :
    622*V L c manyOn ≤ 605*N L c manyOn + 132*leakage L c :=
  cut_price cov (fun _ => width w _) (fun _ => width w _) loc

theorem cuts (cov : Double L) (pos : 0 < n) (w : PartWidth L c) (wr : RestWidth L c)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7) :
    3038*4^d ≤ 3025*(2^d * L.length) + 660*leakage L c :=
  Leak.settle cov pos w loc sz (cut_price cov w wr loc)

theorem seven_parts (cov : Double L) (pos : 0 < n) (w : Five L)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7) :
    3038*4^d ≤ 3025*(2^d * L.length) + 660*leakage L c :=
  cuts cov pos (fun _ => width w _) (fun _ => width w _) loc sz

theorem seven_budget (cov : Double L) (pos : 0 < n) (w : Five L)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7)
    (allowed : 660*leakage L c ≤ 13*4^d) :
    2^d ≤ L.length := by
  have := Leak.seven_parts cov pos w loc sz
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [←Nat.mul_pow,show 2*2=4 by decide]; omega

theorem seven_uniform (cov : Double L) (pos : 0 < n) (w : Five L)
    (loc : LocalBits L c) (sz : ∀ k, size (rest c k) ≤ 7)
    (allowed : 660*census 1 1 (potential L c) ≤ 13*4^d) :
    2^d ≤ L.length :=
  seven_budget cov pos w loc sz (Nat.le_trans (Nat.mul_le_mul_left _ (controlled L c)) allowed)

end Ternary.Active.Refine.Cascade.Leak
