import Ternary.TealExpand

namespace Ternary.Teal
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
open Plover Loon Parula
variable {d K C H p q : Nat} {L X E : List (Box d)} {U V Z Y : Weight d}

/-! Apply the expansion only to the failures. -/

section
open Sanderling
variable {F : List (Weight d)} {a k w : Nat}

def failures (F : List (Weight d)) (w : Nat) (X : List (Box d)) :=
  X.filter (fun B => !(pass F w B))

theorem disjoint (F : List (Weight d)) (w : Nat) (X : List (Box d)) :
    (select F w X).length+(failures F w X).length=X.length := by
  unfold select failures
  induction X with
  | nil => rfl
  | cons b X ih =>
    cases hb : pass F w b <;> simp [hb] <;> omega

theorem all_erased (h : ∀ b ∈ E, pass F w b = false) :
    touch E=erased F w E := by
  funext v
  have hh : (units E v).all (pass F w)=true ↔ countAt E v=0 := by
    constructor
    · intro ht
      unfold countAt
      cases hu : units E v with
      | nil => rfl
      | cons b xs =>
        have hm : b ∈ units E v := by rw [hu]; simp
        have ha := List.all_eq_true.mp ht b hm
        have hb := h b (List.mem_filter.mp hm).1
        simp [ha] at hb
    · intro he
      rw [List.length_eq_zero_iff.mp he]; rfl
  simp only [touch,erased,hh]

theorem failure_cost (h : Expands K X) (ht : testing F) (ha : 0<a)
    (hd : d≤a^2*k) :
    let r := (failures F (4*a*(k+1)+1) X).length
    2^k*d*r ≤ K*F.length*(2^d+(1+5*d)*r) := by
  let E := failures F (2*(2*a*(k+1))+1) X
  have he : ∀ b ∈ E, pass F (2*(2*a*(k+1))+1) b=false := by
    intro b hb
    simpa using (List.mem_filter.mp hb).2
  have hs := protect ht (2*a*(k+1)) E
  rw [←all_erased he] at hs
  have hh := Nat.mul_le_mul_left (2^k) (h E List.filter_sublist _ hs)
  have hb := Nat.mul_le_mul_left K (budget ht ha hd E)
  dsimp only
  rw [show 4*a*(k+1)+1=2*(2*a*(k+1))+1 by grind]
  apply Nat.le_of_mul_le_mul_left _ (show 0<2^d from Nat.pow_pos (by decide))
  rw [show 4^d=2^d*2^d by rw [←Nat.mul_pow]] at hb
  change 2^d*(2^k*d*E.length) ≤ 2^d*(K*F.length*(2^d+(1+5*d)*E.length))
  grind
end

/-! A uniform tail estimate after fixing the sublist. -/

section
open Sanderling

theorem absorb {s r k : Nat} (hd : 0<d) (hk : 12*K*s≤2^k)
    (h : 2^k*d*r ≤ K*s*(2^d+(1+5*d)*r)) :
    2^k*d*r ≤ 2*K*s*2^d := by
  have := Nat.mul_le_mul_right (d*r) hk
  have := Nat.le_mul_of_pos_left (K*s*r) hd
  grind

theorem tails (h : Expands K X) {k : Nat} (h0 : 0<k) (hd : k≤d) :
    ∃ w : Nat, w^2≤324*d*k ∧ ∀ F : List (Weight d), testing F →
      12*K*F.length≤2^k →
      2^k*d*(failures F w X).length ≤ 2*K*F.length*2^d := by
  obtain ⟨a,ha,hh,hw⟩ := radius h0 hd
  refine ⟨_,hw,?_⟩
  intro F ht hk
  exact absorb (by omega) hk (failure_cost h ht ha hh)

/-- First fix one high-price list, then choose *both* the deviation
parameter and the test family. The conclusion counts all failures. -/
theorem uniform_core (hp : p*131<q*3186) :
    ∃ D H : Nat, ∀ {n C : Nat} {W : List (Box n)}, D≤n → Double W →
      0<C → n*W.length≤C*2^n →
      ∃ X : List (Box n), X.Sublist W ∧ p*2^n≤q*n*X.length ∧ Expands (H*C) X ∧
        ∀ k : Nat, 0<k → k≤n → ∃ w : Nat, w^2≤324*n*k ∧
          ∀ F : List (Weight n), testing F → 12*(H*C)*F.length≤2^k →
            2^k*n*(failures F w X).length ≤ 2*(H*C)*F.length*2^n := by
  obtain ⟨D,H,hh⟩ := expanding hp
  refine ⟨D,H,?_⟩
  intro n C W hd cov hC hm
  obtain ⟨X,hx,hp',he⟩ := hh hd cov hC hm
  exact ⟨X,hx,hp',he,fun _ h0 hk => tails he h0 hk⟩
end

end Ternary.Teal
