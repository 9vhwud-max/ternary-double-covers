import Ternary.PrismTightFinal
/-! Extending the integer projection argument to 45 rows. -/
namespace Ternary.Active.Refine.Foot.Offset.SurgeT
open FoldT Chart Lower Corner Cascade Toll Toll.Contact RG High RingTight SpanT
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat}
  {a x y : Window d} {i j k : Fin d}

set_option maxHeartbeats 1200000

/-- Twice the number of edges in an initial binary segment. -/
def C : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 4
  | 4 => 8
  | 5 => 10
  | 6 => 14
  | 7 => 18
  | 8 => 24
  | 9 => 26
  | 10 => 30
  | 11 => 34
  | 12 => 40
  | 13 => 44
  | 14 => 50
  | 15 => 56
  | 16 => 64
  | 17 => 66
  | 18 => 70
  | 19 => 74
  | 20 => 80
  | 21 => 84
  | 22 => 90
  | 23 => 96
  | 24 => 104
  | 25 => 108
  | 26 => 114
  | 27 => 120
  | 28 => 128
  | 29 => 134
  | 30 => 142
  | 31 => 150
  | 32 => 160
  | 33 => 162
  | 34 => 166
  | 35 => 170
  | 36 => 176
  | 37 => 180
  | 38 => 186
  | 39 => 192
  | 40 => 200
  | 41 => 204
  | 42 => 210
  | 43 => 216
  | 44 => 224
  | 45 => 230
  | _ => 0

private theorem join (r s : Nat) (lim : r+s ≤ 45) :
    C r + C s + 2*min r s ≤ C (r+s) := by
  have test : ∀ a b : Fin 46, a.val+b.val ≤ 45 →
      C a.val + C b.val + 2*min a.val b.val ≤ C (a.val+b.val) := by decide +kernel
  exact test ⟨r,by omega⟩ ⟨s,by omega⟩ lim

theorem shadows (f : Window d → Nat) (b : ∀ x, f x ≤ 1) (lim : census 1 1 f ≤ 45) :
    4*(d*census 1 1 f) ≤ sumI (fun k => census 1 1 (pr f k)) + 2*C (census 1 1 f) := by
  induction d with
  | zero => simp
  | succ n ih =>
    let g (u : Cut) (x : Window n) := f (u,x)
    let h (u) := census 1 1 (g u)
    have size : census 1 1 f = h none + (h (some 0)+h (some 1)+h (some 2)) := by
      simp only [census,Nat.one_mul,census_add];rfl
    rw [size] at lim ⊢
    let q (x : Window n) := if g none x + (g (some 0) x + g (some 1) x + g (some 2) x)=0 then 0 else 1
    have head : census 1 1 (pr f 0) = 4*census 1 1 q := by
      rw [census];simp only [Nat.one_mul]
      change census 1 1 (fun x => q x + (q x+q x+q x))=_
      rw [census_add,census_add,census_add];omega
    have dom (u) : h u ≤ census 1 1 q := by
      apply census_mono
      intro x
      have m : g u x ≤ 1 := b _
      unfold q
      split
      · cases u with
        | none => omega
        | some u =>
          rcases (show u=0 ∨ u=1 ∨ u=2 by omega) with rfl|rfl|rfl <;> omega
      exact m
    let p (u) k := census 1 1 (pr (g u) k)
    have tail (k : Fin n) : census 1 1 (pr f k.succ)=
        p none k + (p (some 0) k + p (some 1) k + p (some 2) k) := by
      rw [census];simp only [Nat.one_mul,census_add];rfl
    have recu (u) (l : h u ≤45) : 4*(n*h u) ≤ sumI (p u) + 2*C (h u) :=
      ih (g u) (fun _ => b _) l
    have := recu none (by omega);have := recu (some 0) (by omega)
    have := recu (some 1) (by omega);have := recu (some 2) (by omega)
    have := dom none;have := dom (some 0);have := dom (some 1);have := dom (some 2)
    have := join (h none) (h (some 0)+h (some 1)+h (some 2)) lim
    have := join (h (some 0)+h (some 1)) (h (some 2)) (by omega)
    have := join (h (some 0)) (h (some 1)) (by omega)
    rw [sumI,head,funext tail,sumI_add,sumI_add,sumI_add,Nat.succ_mul n]
    simp only [Nat.mul_add n]
    omega
theorem capacity (g : Fin d → Nat) (cnt : sumI g = 4) (bit : ∀ k, g k ≤ 1) (z : Nat) (lower : 24 ≤ z)
    (f : Window d → Nat) (bin : ∀ x, f x ≤ 1)
    (small : ∀ k, g k=1 → census 1 1 (pr f k) + 2*z ≤ 108 ∧
      4*census 1 1 f ≤ 3*census 1 1 (pr f k)) :
    16*census 1 1 f + 8*z ≤ 432 + 2*C (census 1 1 f) := by
  obtain ⟨k,ck⟩ : ∃ k, g k=1 := by
    apply Classical.byContradiction;intro no
    have z (k) : g k=0 := by have := bit k;have : g k ≠ 1 := fun e => no ⟨k,e⟩;omega
    rw [funext z,sumI_zero] at cnt;contradiction
  let n := census 1 1 f
  have l : n ≤ 45 := by have := small k ck;unfold n;omega
  have row (j) : census 1 1 (pr f j) + 4*n * g j + 2*z * g j ≤ 4*n + 108 * g j := by
    by_cases b : g j=1
    · have := small j b;rw [b];omega
    have q (x) : pr f j x ≤ allAt j f x := by unfold pr;split <;> omega
    have := census_mono 1 1 q
    rw [average] at this
    rw [show g j=0 by have := bit j;omega]
    unfold n;omega
  have r := sumI_mono row
  rw [sumI_add,sumI_add,sumI_mul,cnt,sumI_mul,cnt,sumI_add,sumI_mul 108,cnt] at r
  have con : sumI (fun _ : Fin d => 4*n) = 4*(d*n) := by
    suffices ∀ m, sumI (fun _ : Fin m => 4*n) = 4*(m*n) from this d
    intro m;induction m with
    | zero => simp [sumI]
    | succ m ih => rw [sumI,ih,Nat.succ_mul m];omega
  rw [con] at r
  have b := shadows f bin l
  change 4*(d*n) ≤ _ + 2*C n at b
  change 16*n + 8*z ≤ 432 + 2*C n
  omega

theorem limit (f : Regular L K a i j) (l : 24 ≤ lines L K j) (u : lines L K j ≤ 48)
    (low : 6*subtotal K (occupied L) ≤ 25*lines L K j+2) : False := by
  have t := capacity _ f.dim_sum (dim_bit _ _ _) _ l (vac L K a i j) (by
    intro x;unfold vac grid;(repeat' split) <;> decide) f.small
  have b := f.many
  have ht : census 1 1 (vac L K a i j) ≤ 45 := by
    obtain ⟨k,e⟩ : ∃ k, dims L i j k=1 := by
      apply Classical.byContradiction; intro no
      have zero (k) : dims L i j k=0 := by
        have := dim_bit L i j k
        have : dims L i j k ≠ 1 := fun e => no ⟨k,e⟩;omega
      have := f.dim_sum;rw [funext zero,sumI_zero] at this;contradiction
    have := f.small k e;omega
  have c : ∀ u v : Fin 49, u.val ≤ 45 → 24 ≤ v.val →
      16*u.val + 8*v.val ≤ 432 + 2*C u.val → 12*u.val + 19*v.val < 970 := by decide +kernel
  have := c ⟨census 1 1 (vac L K a i j),by omega⟩ ⟨lines L K j,by omega⟩ ht l t
  change 12*census 1 1 (vac L K a i j) + 19*lines L K j < 970 at this
  omega

theorem small120 (h : Double L) (w : Five L) (s : Island L K a i)
    (m : subtotal K (multiple L) = 0)
    (star : subtotal K (lateHole L)=0 ∨
      subtotal K (spare L) ≤ 11 ∧ subtotal K (single L)=0)
    (u : subtotal K (emptyAt L) ≤ 240)
    (tight : 6*subtotal K (occupied L) ≤ 5*subtotal K (emptyAt L)+2) :
    subtotal K (emptyAt L) < 120 := by
  apply Nat.lt_of_not_ge;intro b
  obtain ⟨j,f,eq⟩ := saturate h w s m (by omega) (by omega)
  have t : Regular L K a i j := by
    refine ⟨f,?_⟩
    rcases star with a|⟨e,r⟩
    · exact fun n z p => High.star h s m a n z p
    exact fun n z p => early h w s m e r n z p
  exact limit t (by omega) (by omega) (by omega)

end Ternary.Active.Refine.Foot.Offset.SurgeT
