import Ternary.AuroraDenseLift

/-! Explicit dense-side and transversal criteria, without any sink requirement. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}


variable {A : List (Box d)} {M : Fin d → Prop}

theorem transversal (h : Double A) (w : Five A)
    (hits : ∀ j, sumI (component A j) = 5 → ∃ i, M i ∧ component A j i = 1) :
    3^size M * (2^(d-size M)+1) ≤ total A (cost M) := by
  apply cut_four h
  refine ⟨by decide,?_,by intro t;contradiction⟩
  intro j _
  have u := w j
  have le (i) : left A M j i ≤ component A j i := by unfold left;split <;> omega
  by_cases eq : sumI (component A j) = 5
  case neg => have := sumI_mono le;omega
  obtain ⟨i,s,q⟩ := hits _ eq
  have lt (k) : left A M j k + (if k=i then 1 else 0) ≤ component A j k := by
    by_cases e : k=i
    · simp [e,left,q,s]
    simpa [e] using le k
  have y := sumI_mono lt
  rw [sumI_add,sumI_delta] at y;omega

variable {L : List (Box (n+1))} {i : Fin (n+1)}

def singles (L : List (Box (n+1))) (i : Fin (n+1)) := (oddSlice L i none).length

theorem lengths (L : List (Box (n+1))) (i : Fin (n+1)) :
    singles L i + ((restrictList L i 0).length + (restrictList L i 1).length +
      (restrictList L i 2).length) = 2*L.length := by
  exact oddSlice_sizes L i

theorem dense (h : Double L) (w : Five L) (i : Fin (n+1)) :
    singles L i + 3*(214*2^n/235+1) ≤ 2*L.length := by
  have b (a) : 214*2^n/235 < (restrictList L i a).length := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<235),Nat.mul_comm _ 235]
    exact SurgeT.Pair.ratio (restrict_double h i a) (inherit_five w i a)
  have := lengths L i;have := b 0;have := b 1;have := b 2;omega

theorem dense_test (h : Double L) (w : Five L)
    (many : 298*2^n ≤ 235*singles L i) : 2^(n+1) < L.length := by
  have := dense h w i;rw [Nat.pow_succ];omega

theorem dense_unique (h : Double L) (w : Five L) (q : UniqueFive L) (i : Fin (n+1)) :
    singles L i + 3*(353*2^n/384+1) ≤ 2*L.length := by
  have u (a) : UniqueFive (restrictList L i a) := by
    have r (j) (s : sumI (component (restrictList L i a) j) = 5) :
        sumI (component L (skip i j)) = 5 ∧
        component (restrictList L i a) j = (fun l => component L (skip i j) (skip i l)) := by
      have e := inherit_size L i a j
      have b := w (skip i j)
      refine ⟨by omega,funext (HubBox.full_sum (smaller L i a j) ?_)⟩
      have t := sumI_mono (smaller L i a j)
      rw [split _ i] at b;omega
    intro j l p z
    rw [(r j p).2,(r l z).2,q _ _ (r j p).1 (r l z).1]
  have b (a) : 353*2^n/384 < (restrictList L i a).length := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0<384),Nat.mul_comm _ 384]
    exact Surge.odd_ratio (restrict_double h i a) (inherit_five w i a) (u a)
  have := lengths L i;have := b 0;have := b 1;have := b 2;omega

theorem unique_test (h : Double L) (w : Five L) (q : UniqueFive L)
    (many : 477*2^n ≤ 384*singles L i) : 2^(n+1) < L.length := by
  have := dense_unique h w q i;rw [Nat.pow_succ];omega

def Hits (L : List (Box d)) (i : Fin d) :=
  ∀ j, sumI (component L j) = 5 → component L j i = 1

theorem dense_one (h : Double L) (w : Five L) (e : Hits L i) :
    singles L i + 3*(2^n+1) ≤ 2*L.length := by
  have c (a j) : sumI (component (restrictList L i a) j) ≤ 4 := by
    have b := w (skip i j)
    have t := inherit_size L i a j
    have := e (skip i j)
    omega
  have u (a) := strict_four (restrict_double h i a) (c a)
  have := lengths L i;have := u 0;have := u 1;have := u 2;omega

theorem block_test (h : Double L) (w : Five L) (e : Hits L i)
    (many : 2^n ≤ singles L i + 2) : 2^(n+1) < L.length := by
  have := dense_one h w e;rw [Nat.pow_succ];omega

theorem block_low (h : Double L) (w : Five L) (q : UniqueFive L)
    (s : sumI (component L i) = 5) (m : L.length ≤ 2^(n+1)) :
    singles L i + 3 ≤ 2^n := by
  have e : Hits L i := by intro j a;rw [q j i a s];exact ite_eq_left ⟨.nil _,.nil _⟩
  have := dense_one h w e;rw [Nat.pow_succ] at m;omega

end Ternary.AuroraDense
