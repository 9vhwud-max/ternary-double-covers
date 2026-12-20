import Ternary.Pocket
import Ternary.PocketCap

/-! Uniform lower bound with no block or independence hypothesis. -/
namespace Ternary.Active.Refine.Foot.Offset.Toll
open Chart Lower Corner Cascade
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x : Window d} {i j k : Fin d}

private theorem join (f : Path L i j) (g : Path L j k) : Path L i k := by
  induction g with
  | nil => exact f
  | step _ e ih => exact .step ih e

private theorem rank_le (g : Path L i j) : rank L i ≤ rank L j := by
  induction g with
  | nil => exact Nat.le_refl _
  | step _ q ih => exact Nat.le_trans ih (ordered _ _ q)

theorem per_direction (w : Five L) (s : Island L K a i) (low : subtotal K (spare L) < 20)
    (j : Fin d) : census 1 1 (mark L K j) ≤ 54 * component L i j := by
  have owns (x) (n : mark L K j x ≠ 0) : K x ≠ 0 ∧ Top L j x := by
    unfold mark at n; split at n
    · assumption
    contradiction
  by_cases u : ∃ x, mark L K j x ≠ 0
  · obtain ⟨x,m⟩ := u
    obtain ⟨n,p⟩ := owns x m
    have r := (fixed_outside s.direction (s.connected x n)).2 j p.1.1.1
    have fi : component L i j = 1 := ite_eq_left (same_component r.symm)
    have eq (k) (e : component L i k ≠ 0) : rank L j = rank L k := by
      have a : Path L i k ∧ Path L k i := by
        unfold component at e; split at e
        · assumption
        contradiction
      exact r.trans (Nat.le_antisymm (rank_le a.1) (rank_le a.2))
    obtain ⟨k,jk,fk⟩ : ∃ k, j ≠ k ∧ component L i k = 1 := by
      apply Classical.byContradiction; intro no
      have b (k) : component L i k ≤ if k=j then 1 else 0 := by
        by_cases e : k=j
        · subst k; simp [fi]
        have := fun v => no ⟨k,Ne.symm e,v⟩
        rw [ite_eq_right e]; unfold component at *; split <;> grind
      have t := sumI_mono b
      rw [sumI_delta] at t
      have q := competitors x p.1.1.1
      rw [p.1.1.2.2.2.1] at q
      have same : component L j = component L i := by
        funext l
        have b := same_component r
        have y : (Path L j l ∧ Path L l j) ↔ (Path L i l ∧ Path L l i) :=
          ⟨fun h => ⟨join b.2 h.1,join h.2 b.1⟩,fun h => ⟨join b.1 h.1,join h.2 b.2⟩⟩
        simp only [component,y]
      rw [same] at q; omega
    rw [fi,Nat.mul_one]
    exact pencil jk (component L i) fi fk (w i) a (mark L K j)
      (fun y h => s.fixed y (owns y h).1)
      (fun y h => (owns y h).2.1.2.1)
      (fun y h l e ne => (transverse w s low (owns y h).1 (owns y h).2 ne (eq l e)).1)
      (cap_two w s low jk (eq k (by omega)))
  have z (y) : mark L K j y = 0 := Classical.byContradiction (fun b => u ⟨y,b⟩)
  rw [funext z,census_const,Nat.zero_mul]; exact Nat.zero_le _

theorem sparse_spare (h : Double L) (w : Five L) (s : Island L K a i)
    (low : subtotal K (spare L) < 20) :
    2 * subtotal K (emptyAt L) ≤ 540 + subtotal K (spare L) := by
  have u := sumI_mono (per_direction w s low)
  rw [sumI_mul,←census_sumI 1 1 (mark L K)] at u
  have cost (x) : 2*(K x * emptyAt L x) ≤ 2*sumI (fun j => mark L K j x) + K x * spare L x := by
    by_cases n : K x=0
    · simp [n]
    by_cases z : count L x=0
    · have m : K x=1 := by have := s.binary x; omega
      rw [m,show emptyAt L x = 1 by simp [emptyAt,z]]
      by_cases v : spare L x < 2
      · obtain ⟨j,g⟩ := live_at h z
        obtain ⟨y,b⟩ := pure_of_small z g (by omega)
        have r : mark L K j x = 1 := ite_eq_left ⟨n,y,by omega⟩
        have t := sumI_ge (fun j => mark L K j x) j
        rw [r] at t; omega
      omega
    simp [emptyAt,z]
  have b := census_mono 1 1 cost
  rw [census_mul,census_add,census_mul] at b
  have := w i
  unfold subtotal; omega

theorem island (h : Double L) (w : Five L) (s : Island L K a i) :
    10 * subtotal K (emptyAt L) ≤ 279 * subtotal K (spare L) := by
  by_cases q : subtotal K (spare L) < 20
  · have := sparse_spare h w s q
    have := local_min h w s
    omega
  have live : Outer.Stable L (fun _ => True) K := by
    intro j x p
    exact s.closed x j ⟨⟨p.1.2.1,fun k => p.1.2.2 k trivial⟩,p.2⟩
  have active (x) (_ : K x ≠ 0) (z : count L x = 0) : Cascade.active L (fun _ => True) x = 1 := by
    obtain ⟨j,p⟩ := live_at h z
    exact ite_eq_left ⟨j,trivial,p.1.1⟩
  have r := Outer.ratio_holes h (Block.width w _) K active live
  have e := Relax.volume L K
  have b : census 1 1 K ≤ 1024 := Nat.le_trans s.size
    (Nat.pow_le_pow_right (show 0 < 4 by decide) (w i))
  omega

theorem aggregate (h : Double L) (w : Five L) : 10 * holes L ≤ 279 * unused L := by
  rw [←total_spare,holes,←census_mul,←census_mul]
  apply Nat.le_of_not_lt; intro bad
  obtain ⟨K,b,cl,loss,path⟩ := minimal _ _ bad L
  obtain ⟨a,ha,z⟩ : ∃ a, K a ≠ 0 ∧ count L a = 0 := by
    apply Classical.byContradiction; intro no
    apply Nat.not_le_of_lt loss
    apply census_mono; intro y
    by_cases n : K y = 0
    · simp [n]
    have m : count L y ≠ 0 := fun e => no ⟨y,n,e⟩
    simp [emptyAt,m]
  obtain ⟨i,hi⟩ := live_at h z
  have fix (x) (m : K x ≠ 0) := (fixed_outside hi (path a x ha m)).1
  have s : Island L K a i := ⟨b,cl,by have := b a; omega,z,hi,fun x => path a x ha,fix,
    size_bound _ _ _ b fix⟩
  have e := island h w s
  simp only [Nat.mul_left_comm _ 279,Nat.mul_left_comm _ 10,census_mul] at loss
  exact Nat.not_le_of_lt loss e

theorem reserve_ratio (h : Double L) (w : Five L) :
    335020 * 2^d + 3069 * total L thinFee < 368390 * L.length := by
  have u := strengthened h w
  have b := aggregate h w
  have c := compulsory h
  obtain ⟨e,m⟩ := Dispatch.mass h
  apply Nat.lt_of_mul_lt_mul_left (a:=2^d)
  rw [Nat.mul_add,Nat.mul_left_comm,←Nat.mul_pow,show 2*2=4 by decide,
    Nat.mul_left_comm (2^d),Nat.mul_left_comm (2^d)]
  omega

theorem uniform (h : Double L) (w : Five L) :
    33502 * 2^d < 36839 * L.length := by
  have := reserve_ratio h w
  omega

end Ternary.Active.Refine.Foot.Offset.Toll
