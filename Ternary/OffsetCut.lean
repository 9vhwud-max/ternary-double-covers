import Ternary.OffsetUnion
import Ternary.Basin

/-! Localize only the bills. A later-rank transfer may cross the cut,
so its reserve must still be taken from the full grid. -/
namespace Ternary.Active.Refine.Foot.Offset
open Chart Lower
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}

private theorem dist (f g : Window d → Nat) :
    subtotal K (fun c => f c + g c) = subtotal K f + subtotal K g := by
  simp only [subtotal,Nat.mul_add,census_add]

private theorem scale_by (a : Nat) (f : Window d → Nat) :
    subtotal K (fun c => a*f c) = a * subtotal K f := by
  simp only [subtotal,Nat.mul_left_comm _ a,census_mul]

private theorem sum_dir (f : Fin d → Window d → Nat) :
    subtotal K (fun c => sumI (fun i => f i c)) = sumI (fun i => subtotal K (f i)) := by
  simp only [subtotal,←sumI_mul]
  exact census_sumI 1 1 (fun i c => K c * f i c)

noncomputable def demand (L : List (Box d)) (K : Window d → Nat) :=
  60*census 1 1 K + 24*subtotal K (single L) + 36*subtotal K (idle L)

theorem closed_bill (h : Double L) (w : Five L) (cl : ClosedOn L K) :
    demand L K ≤ 60*subtotal K (count L) + subtotal K (fun c => sumI (fun i => bill L i c)) := by
  let P (i : Fin d) (c : Window d) := (5+2*single L c) * pay L i c
  let Q (i : Fin d) (c : Window d) := count L c * pay L i c + bill L i c
  have row (i : Fin d) : subtotal K (P i) ≤ subtotal K (fun c => 5 * Q i c) := by
    apply along_closed cl i
    · intro c no
      simp [P,pay,vote,no]
    intro c
    have u := billed_line h w i c
    unfold P Q
    simp only [allAt,sum4,sum3,Nat.mul_add] at u ⊢
    omega
  have whole := sumI_mono row
  simp only [scale_by,sumI_mul,←sum_dir P,←sum_dir Q] at whole
  have hr := census_mono 1 1 (fun c => Nat.mul_le_mul_left (K c) (idle_charge h c))
  change subtotal K (fun c => (5+2*single L c)*reserve L c + 180*idle L c) ≤
    subtotal K (fun c => 5*(count L c * reserve L c)) at hr
  rw [dist,scale_by,scale_by] at hr
  have hs := Nat.add_le_add hr whole
  rw [Nat.add_right_comm,←Nat.mul_add,←dist,←dist] at hs
  have e : (fun c => (5+2*single L c)*reserve L c + sumI (fun i => P i c)) =
      fun c => 60 * (5+2*single L c) := by
    funext c
    unfold P
    rw [sumI_mul,← Nat.mul_add,Refine.pooled w,Nat.mul_comm]
  have f : (fun c => count L c*reserve L c + sumI (fun i => Q i c)) =
      fun c => 60*count L c + sumI (fun i => bill L i c) := by
    funext c
    unfold Q
    rw [sumI_add,sumI_mul,← Nat.add_assoc,← Nat.mul_add,Refine.pooled w,Nat.mul_comm _ 60]
  rw [e,f,scale_by,dist,scale_by,dist,scale_by] at hs
  have v : subtotal K (fun _ => 5) = 5*census 1 1 K := by
    unfold subtotal; simp only [Nat.mul_comm _ 5,census_mul]
  unfold demand; omega

/-- Only lines in K need be priced, and actual shortfalls suffice. -/
def CoversCut (L : List (Box d)) (K : Window d → Nat) (C : List (List (Box d)))
    (q : List (Box d) → Nat) :=
  ∀ i x, K x = 1 → pure L i x → 0 < actual L i x →
    carriers L i x ∈ C ∧ actual L i x ≤ q (carriers L i x)

theorem cut_cap (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (bin : ∀ x, K x ≤ 1) (full : CoversCut L K C q) :
    subtotal K (fun x => sumI (fun i => pureBill L i x)) ≤ total C (fun T => q T * credit 5 T) := by
  classical
  have f (i) (x) : K x * pureBill L i x ≤ total C (fun T => q T * tagged L T i x) := by
    by_cases z : K x = 0
    · simp [z]
    have one : K x = 1 := by have := bin x; omega
    rw [one,Nat.one_mul]
    by_cases n : pure L i x
    · rw [pureBill,ite_eq_left n]
      by_cases e : 0 < actual L i x
      · obtain ⟨m,b⟩ := full _ _ one n e
        obtain ⟨l,t,eq⟩ := List.append_of_mem m
        rw [eq]
        simp only [total,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
        have g : tagged L (carriers L i x) i x = 1 := by simp [tagged,n,e]
        rw [g,Nat.mul_one]
        have := rate_bound h w n
        omega
      omega
    simp [pureBill,n]
  have b (C : List (List (Box d))) (i) :
      census 1 1 (fun x => total C (fun T => q T * tagged L T i x)) =
        total C (fun T => q T * census 1 1 (tagged L T i)) := by
    induction C with
    | nil => simp [census_const]
    | cons a C ih => simp only [total_cons,census_add,ih,census_mul]
  have u := sumI_mono fun i => census_mono 1 1 (f i)
  simp only [b] at u
  rw [sumI_swap C (fun i T => q T * census 1 1 (tagged L T i))] at u
  simp only [sumI_mul] at u
  have bound := Nat.le_trans u (total_le C _ (fun T => q T * credit 5 T) (fun T _ =>
    Nat.mul_le_mul_left _ (tagged_cap h w T)))
  rw [sum_dir (pureBill L)]; exact bound


theorem cut_ledger (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K) (full : CoversCut L K C q) :
    9*demand L K ≤ 540*subtotal K (count L) + 110*census 1 1 (single L) +
      9*total C (fun T => q T * credit 5 T) := by
  have e (x) : K x * sumI (fun i => bill L i x) + 10*(occupied L x * late L x) ≤
      K x * sumI (fun i => pureBill L i x) + 10*late L x := by
    rcases (show K x = 0 ∨ K x = 1 by have := bin x; omega) with z|z
    · simp only [z,Nat.zero_mul,Nat.zero_add]
      unfold occupied; split <;> simp
    simpa only [z,Nat.one_mul] using split_bill h w x
  have a := census_mono 1 1 e
  rw [census_add,census_add,census_mul,census_mul] at a
  have l := late_occupied h w
  have s := census_mono 1 1 (late_single L)
  have c := cut_cap h w C q bin full
  have b := closed_bill h w cl
  change subtotal K (fun x => sumI (fun i => bill L i x)) + 10*census 1 1 (fun x => occupied L x * late L x) ≤
    subtotal K (fun x => sumI (fun i => pureBill L i x)) + 10*census 1 1 (late L) at a
  omega

noncomputable def due (L : List (Box d)) (K : Window d → Nat) :=
  120*census 1 1 K + 40*subtotal K (single L) + subtotal K (thinMass L)

theorem local_marks (h : Double L) (w : Five L) (cl : ClosedOn L K) :
    due L K ≤ 120*subtotal K (count L) +
      2*subtotal K (fun c => sumI (fun i => bill L i c)) +
      12*subtotal K (fun c => sumI (fun i => extra L i c)) := by
  let Q (i : Fin d) (c : Window d) := count L c * pay L i c
  have row (i : Fin d) : subtotal K (debit L i) ≤ subtotal K
      (fun c => 2 * Q i c + 2 * bill L i c + 12 * extra L i c) := by
    apply along_closed cl i
    · intro c no; simp [debit,pay,vote,no]
    intro c
    have u := marked_line h w i c
    simp only [allAt,sum4,sum3,Q,Nat.mul_add] at u ⊢
    omega
  have whole := sumI_mono row
  simp only [dist,scale_by,sumI_add,sumI_mul,←sum_dir (debit L),←sum_dir Q,
    ←sum_dir (bill L),←sum_dir (extra L)] at whole
  have hr := census_mono 1 1 (fun c => Nat.mul_le_mul_left (K c) (receipt h w c))
  change subtotal K (fun c => 120+40*single L c+thinMass L c) ≤
    subtotal K (fun c => sumI (fun i => debit L i c) + 2*(count L c * reserve L c)) at hr
  rw [dist,dist,scale_by,dist,scale_by] at hr
  have q : subtotal K (fun x => sumI (fun i => Q i x)) +
      subtotal K (fun x => count L x * reserve L x) = 60*subtotal K (count L) := by
    have a (x) : sumI (fun i => Q i x) + count L x*reserve L x = 60*count L x := by
      unfold Q
      rw [sumI_mul,←Nat.mul_add,Nat.add_comm _ (reserve L _),Refine.pooled w,Nat.mul_comm]
    rw [←dist,funext a,scale_by]
  have v : subtotal K (fun _ => 120) = 120*census 1 1 K := by
    unfold subtotal; simp only [Nat.mul_comm _ 120,census_mul]
  unfold due; omega

theorem local_clearing (h : Double L) (w : Five L) (C : List (List (Box d)))
    (q : List (Box d) → Nat) (bin : ∀ x, K x ≤ 1) (cl : ClosedOn L K) (full : CoversCut L K C q) :
    9*due L K ≤ 1080*subtotal K (count L) + 352*census 1 1 (single L) +
      18*total C (fun T => q T * credit 5 T) := by
  have e (x) : K x * sumI (fun i => bill L i x) + 10*(occupied L x * late L x) ≤
      K x * sumI (fun i => pureBill L i x) + 10*late L x := by
    rcases (show K x = 0 ∨ K x = 1 by have := bin x; omega) with z|z
    · simp only [z,Nat.zero_mul,Nat.zero_add]
      unfold occupied; split <;> simp
    simpa only [z,Nat.one_mul] using split_bill h w x
  have a := census_mono 1 1 e
  rw [census_add,census_add,census_mul,census_mul] at a
  have l := late_occupied h w
  have s := census_mono 1 1 (late_single L)
  have c := cut_cap h w C q bin full
  have b := local_marks h w cl
  have m (x) : K x * sumI (fun i => extra L i x) + occupied L x * late L x ≤ late L x := by
    have l := Nat.mul_le_mul_right (sumI (fun i => extra L i x)) (bin x)
    rw [Nat.one_mul] at l
    have := sum_extra L x
    omega
  have r := census_mono 1 1 m
  rw [census_add] at r
  change subtotal K (fun x => sumI (fun i => extra L i x)) +
    census 1 1 (fun x => occupied L x * late L x) ≤ census 1 1 (late L) at r
  change subtotal K (fun x => sumI (fun i => bill L i x)) + 10*census 1 1 (fun x => occupied L x * late L x) ≤
    subtotal K (fun x => sumI (fun i => pureBill L i x)) + 10*census 1 1 (late L) at a
  omega

end Ternary.Active.Refine.Foot.Offset
