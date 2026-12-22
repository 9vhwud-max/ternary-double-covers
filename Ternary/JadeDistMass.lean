import Ternary.JadeDistMerge
import Ternary.IrisEnergy
import Ternary.FlareCutEven

/-! Live neighbours and the parity of ordinary marks. -/
namespace Ternary.JadeDist
open Lower Chart DawnMix Beacon Active.Refine.Foot.Offset.Carrier SupportCode
set_option maxHeartbeats 2600000
variable {d : Nat} {b c : Box d} {A M L : List (Box d)}

def atZero (b c : Box d) := if dist b c = 0 then jointSize b c else 0
def atOne (b c : Box d) := if dist b c = 1 then jointSize b c else 0
def atFar (b c : Box d) := if 2 ≤ dist b c then jointSize b c else 0
def farCount (b c : Box d) := if 2 ≤ dist b c ∧ 0 < jointSize b c then 1 else 0
def friend (b c : Box d) := if 0 < dist b c ∧ 0 < jointSize b c then 1 else 0

private theorem single {L : List (Box d)} (n : L.Nodup) (g : Box d → Nat) {v : Nat}
    (p : ∀ b ∈ L, g b ≤ v) (q : ∀ b ∈ L, ∀ c ∈ L, 0 < g b → 0 < g c → b=c) :
    total L g ≤ v := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons b L ih =>
    rw [total_cons]
    by_cases e : g b = 0
    · rw [e,Nat.zero_add]
      exact ih (List.nodup_cons.mp n).2
        (fun c u => p c (List.mem_cons_of_mem _ u))
        (fun c u a w => q c (List.mem_cons_of_mem _ u) a (List.mem_cons_of_mem _ w))
    have z : total L g ≤ total L (fun _ => 0) := by
      apply total_le;intro c w
      apply Nat.le_of_not_gt;intro r
      have := q b List.mem_cons_self c (List.mem_cons_of_mem _ w) (by omega) r
      exact (List.nodup_cons.mp n).1 (this.symm ▸ w)
    rw [total_const,Nat.zero_mul] at z
    have := p b List.mem_cons_self;omega

theorem diagonal (n : L.Nodup) (b : Box d) : total L (atZero b) ≤ 2^d := by
  apply single n
  · intro c _
    have := IrisDist.separated b c (Nat.zero_le _)
    unfold atZero;split
    · simpa using this
    exact Nat.zero_le _
  intro c _ a _ p q
  unfold atZero at p q
  have e : dist b c = 0 := by split at p <;> omega
  have v : dist b a = 0 := by split at q <;> omega
  exact (zero e).symm.trans (zero v)

theorem first (h : Tight A M) (sub : ∀ c ∈ L, c ∈ A++M) (n : L.Nodup)
    (u : b ∈ A++M) : 2*total L (atOne b) ≤ 2^d := by
  rw [←total_scale]
  apply single n
  · intro c _
    have v := pairDiscount b c
    unfold atOne
    split
    · next e => rw [e,Nat.pow_one] at v;exact v
    simp
  have r (c) (p : 0 < 2*atOne b c) : Edge b c := by
    unfold atOne at p
    split at p
    · exact ⟨by assumption,by omega⟩
    omega
  exact fun c i a j p q => matching h u (sub c i) (sub a j) (r c p) (r a q)

theorem row (b : Box d) (L : List (Box d)) :
    total L (jointSize b) = total L (atZero b) + total L (atOne b) + total L (atFar b) := by
  rw [←total_plus,←total_plus]
  apply congrArg (total L);funext c
  unfold atZero atOne atFar
  split <;> split <;> split <;> omega

theorem enough (h : Mixed A M) (u : b ∈ A) : 2*2^d ≤ total A (jointSize b) := by
  have ev : FlareCut.Balanced A := by intro x;have := h x;omega
  have f (x : Window d) : 2*oddHit x b ≤ total A (fun c => oddHit x b * oddHit x c) := by
    have even : total A (oddHit x) % 2 = 0 :=
      (CometInd.totalMod A (vol x)).trans (FlareCut.evenTotal ev x)
    have k : oddHit x b ≤ total A (oddHit x) := by
      obtain ⟨R,S,e⟩ := List.mem_iff_append.mp u
      rw [e];simp [total];omega
    rw [total_scale]
    by_cases z : oddHit x b = 0
    · simp [z]
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  have v := census_mono 1 1 f
  rw [census_mul,odd_count,census_total 1 1 A (fun x c => oddHit x b * oddHit x c)] at v
  exact v

theorem pressure (h : Tight A M) (u : b ∈ A) : 2^d ≤ 2*total A (atFar b) := by
  have n := (List.nodup_append.mp (unique h.1)).1
  have k := diagonal n b
  have m := first h (fun c v => List.mem_append.mpr (Or.inl v)) n (List.mem_append.mpr (Or.inl u))
  have r := row b A;have := enough h.1.1 u
  omega

theorem degree (h : Tight A M) (u : b ∈ A) :
    2 ≤ total A (farCount b) ∧ 3 ≤ total A (friend b) := by
  have z (c : Box d) : 4*atFar b c ≤ 2^d*farCount b c := by
    have e := pairDiscount b c
    by_cases p : 2 ≤ dist b c
    · have v := Nat.pow_le_pow_right (show 0 < (2:Nat) by decide) p
      have a := Nat.le_trans (Nat.mul_le_mul_right (jointSize b c) v) e
      unfold farCount atFar
      simp only [p,ite_true,true_and]
      split <;> simp <;> omega
    simp [farCount,atFar,p]
  have y (c : Box d) : 4*(atFar b c+atOne b c) ≤ 2^d*friend b c + 2*atOne b c := by
    by_cases p : dist b c = 1
    · have v := pairDiscount b c
      rw [p,Nat.pow_one] at v
      simp only [atFar,atOne,friend,p,ite_true]
      split <;> split <;> simp <;> omega
    have e : farCount b c = friend b c := by
      unfold farCount friend;split <;> split <;> omega
    have := z c;rw [e] at this
    simp only [atOne,ite_eq_right p,Nat.add_zero,Nat.mul_zero];omega
  have n := (List.nodup_append.mp (unique h.1)).1
  have k := diagonal n b
  have m := first h (fun c v => List.mem_append.mpr (Or.inl v)) n (List.mem_append.mpr (Or.inl u))
  have r := row b A;have := enough h.1.1 u
  have v := total_le A _ _ (fun c _ => z c)
  have f := total_le A _ _ (fun c _ => y c)
  simp only [total_scale,total_plus] at v f
  constructor <;> apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d) <;> omega

end Ternary.JadeDist
