import Ternary.RelaxPrice
import Ternary.LeakPairs

/-! Sample two axes with replacement from the first odd rank.
The diagonal samples have a better price than distinct pairs. -/
namespace Ternary.Active.Refine.Cascade.GateSix
open Lower Chart Relax
open scoped Classical
variable {d : Nat} {L : List (Box d)} {K : Window d → Nat} {r : Nat} {i j : Fin d}

abbrev Six (L : List (Box d)) := ∀ i, sumI (component L i) ≤ 6

def Fixed (L : List (Box d)) (K : Window d → Nat) :=
  ∀ i x, field L i x % 2 = 1 → ∀ u, K (put x i u) = K x

noncomputable def hit (L : List (Box d)) (r : Nat) (x : Window d) (i : Fin d) :=
  if field L i x % 2 = 1 then slot L r i else 0

noncomputable def miss (L : List (Box d)) (r : Nat) (x : Window d) (i : Fin d) :=
  if field L i x % 2 = 1 then 0 else slot L r i

noncomputable def score (L : List (Box d)) (r : Nat) (x : Window d) (i j : Fin d) :=
  117 * (hit L r x i * slot L r j + miss L r x i * hit L r x j) +
  78 * (hit L r x i * (if j=i then 1 else 0)) +
  (if Later L r x then 45 else 0) * (miss L r x i * miss L r x j)

private theorem stay (st : Fixed L K) (a : r ≤ rank L i) {x}
    (o : field L i x % 2 = 1) (u : Cut) :
    sector L K r (put x i u) = sector L K r x := by
  have q : Front L r (put x i u) ↔ Front L r x := by
    refine ⟨fun b => ?_,fun b => front_move b a o u⟩
    have b' : field L i (put x i u) % 2 = 1 := by rw [field_self,o]
    simpa only [put_twice,put_back] using front_move b a b' (axis x i)
  simp only [sector,q,st i x o u]

theorem sample (cov : Double L) (w : Six L) (st : Fixed L K) (r : Nat)
    (i j : Fin d) :
    subtotal (sector L K r) (fun x => emptyAt L x * score L r x i j) ≤
      slot L r i * slot L r j * (65 * subtotal (sector L K r) (occupied L)) := by
  by_cases a : rank L i = r
  · by_cases b : rank L j = r
    · let M := sector L K r
      let A k := k=i ∨ k=j
      let T k := r < rank L k
      let U (x) := M x * active L A x
      let R (x) := (if active L A x = 1 then 0 else M x)
      let W (x) := R x * active L T x
      have small (k) : sumI (band L A k) ≤ (if j=i then 0 else 1)+1 := by
        have e (v) : band L A k v ≤
            (if v=i then 1 else 0) + (if j=i then 0 else 1)*(if v=j then 1 else 0) := by
          unfold band component A; grind
        have := sumI_mono e
        rw [sumI_add,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.add_comm] at this
        exact this
      have pu : (if j=i then 195 else 117) * subtotal U (emptyAt L) ≤
          65 * subtotal U (occupied L) := by
        have ok (k) (a' : A k) (x) (o : field L k x % 2 = 1) (u) : M (put x k u) = M x := by
          apply stay st _ o
          rcases a' with rfl|rfl <;> omega
        have h := Cascade.pay cov A M ok (s:=if j=i then 0 else 1) (fun k _ => small k)
        change 9 * subtotal U (emptyAt L) ≤ (3+2*(if j=i then 0 else 1))*subtotal U (occupied L) at h
        by_cases q : j=i <;> simp [q] at h ⊢ <;> omega
      have odd (x) : active L A x = 1 ↔ field L i x % 2 = 1 ∨ field L j x % 2 = 1 := by
        have h : (∃ k, A k ∧ field L k x % 2 = 1) ↔
            field L i x % 2 = 1 ∨ field L j x % 2 = 1 := by
          constructor
          · rintro ⟨k,e,g⟩; rcases e with h|h <;> subst k <;> simp [g]
          rintro (h|h)
          · exact ⟨i,Or.inl rfl,h⟩
          exact ⟨j,Or.inr rfl,h⟩
        simp [active,h]; omega
      have pw : 45 * subtotal W (emptyAt L) ≤ 65 * subtotal W (occupied L) := by
        have ok (k) (t : T k) (x) (o : field L k x % 2 = 1) (u) : R (put x k u) = R x := by
          change r < rank L k at t
          simp only [R,M,stay st (Nat.le_of_lt t) o,odd,
            unchanged o (by omega : rank L i < rank L k) u,
            unchanged o (by omega : rank L j < rank L k) u]
        have width (k) (_ : T k) : sumI (band L T k) ≤ 5+1 := by
          apply Nat.le_trans _ (w k); apply sumI_mono; intro v
          unfold band; split <;> omega
        have h := Cascade.pay cov T R ok (s:=5) width
        change 9*subtotal W (emptyAt L) ≤ 13*subtotal W (occupied L) at h
        omega
      have pc : subtotal U (occupied L) + subtotal W (occupied L) ≤ subtotal M (occupied L) := by
        unfold subtotal; rw [←census_add]; apply census_mono
        intro x; rw [←Nat.add_mul]; apply Nat.mul_le_mul_right
        have lo := outside_odd (L:=L) (A:=A) x
        have up := outside_odd (L:=L) (A:=T) x
        rcases (show active L A x = 1 ∨ active L A x = 0 by omega) with e|e <;>
          rcases (show active L T x = 1 ∨ active L T x = 0 by omega) with f|f <;> simp [U,W,R,e,f]
      have eq : subtotal M (fun x => emptyAt L x * score L r x i j) =
          (if j=i then 195 else 117) * subtotal U (emptyAt L) + 45 * subtotal W (emptyAt L) := by
        unfold subtotal; rw [←census_mul,←census_mul,←census_add]
        apply congrArg (census 1 1); funext x
        have g : active L A x = (if field L i x % 2 = 1 ∨ field L j x % 2 = 1 then 1 else 0) := by
          have := outside_odd (L:=L) (A:=A) x
          have := odd x
          split <;> omega
        have h : active L T x = if Later L r x then 1 else 0 := by
          unfold active Later T; split <;> rfl
        simp only [U,W,R,g,h,score,hit,miss,slot,a,b,ite_true]
        by_cases f : field L i x % 2 = 1 <;> by_cases l : field L j x % 2 = 1 <;>
          by_cases t : Later L r x <;> by_cases n : j=i <;>
          simp [f,l,t,n] <;> grind
      rw [show slot L r i = 1 by simp [slot,a],show slot L r j = 1 by simp [slot,b],
        Nat.one_mul]
      change subtotal M _ ≤ 65 * subtotal M (occupied L)
      rw [eq]; omega
    have ne : j ≠ i := fun h => b (h ▸ a)
    have z (x) : score L r x i j = 0 := by simp [score,hit,miss,slot,b,ne]
    simp [subtotal,z,census_const]
  have z (x) : score L r x i j = 0 := by simp [score,hit,miss,slot,a]
  simp [subtotal,z,census_const]

end Ternary.Active.Refine.Cascade.GateSix
