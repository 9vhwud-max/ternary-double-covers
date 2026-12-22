import Ternary.GaleTieLocal
import Ternary.Slice

/-! The first moment of odd-tail counts on every mixed cover. -/
namespace Ternary.GaleTie
open Lower Chart DawnMix EmberPattern FlarePick SupportCode
set_option maxHeartbeats 2400000
variable {d : Nat}

/-- One slot, measured on the original ordinary and mask lists. -/
private theorem slot {A M : List (Box (d+1))} (lo : Floor d) (h : Mixed A M)
    (i : Fin (d+1)) : 3*2^d ≤ total A (fun b => 1 + isPair (axis b i)) +
      total M (fun b => 1 + isPair (axis b i)) := by
  have ext {n : Nat} (x : Box (n+1)) (p : Point n) (j : Fin (n+1)) (v : I) :
      hit x (extendAt p j v) = (axis x j).hit v * hit (shrink x j) p := by
    induction n with
    | zero => rw [show j = 0 by omega];rfl
    | succ n ih =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j =>
        change x.1.hit p.1 * hit x.2 (extendAt p.2 j v) =
          (axis x.2 j).hit v * (x.1.hit p.1 * hit (shrink x.2 j) p.2)
        rw [ih,Nat.mul_left_comm]
  have m (v : I) : Mixed (restrictList A i v) (restrictList M i v) := by
    intro t
    change total (restrictList A i v) (fun b => hit b t) +
      2*total (restrictList M i v) (fun b => hit b t) = 2
    simp only [restrict_total,←ext]
    exact h (extendAt t i v)
  have cost (L : List (Box (d+1))) :
      total L (fun b => 1 + isPair (axis b i)) =
        tri (fun v => (restrictList L i v).length) := by
    have e (v : I) : (restrictList L i v).length = total L (fun b => (axis b i).hit v) := by
      simpa only [total_const,Nat.one_mul,Nat.mul_one] using
        restrict_total L i v (fun _ => 1)
    simp only [tri,e,←total_plus,side_mass]
  rw [cost,cost]
  have b (v) := lo _ _ (m v)
  have := b 0;have := b 1;have := b 2
  simp only [tri];omega

private theorem constant (n a : Nat) : sumI (fun _ : Fin n => a) = n*a := by
  induction n with
  | zero => simp [sumI]
  | succ n ih => simp only [sumI,ih,Nat.succ_mul,Nat.add_comm]

def massTail (A : List (Box (d+3))) := total A (fun b => d + pairs (tail b))

theorem axisBudget {A M : List (Box (d+3))} (lo : Floor (d+2)) (h : Mixed A M) :
    d * (3 * 2^(d+2)) ≤ massTail A + massTail M := by
  have step (i : Fin d) : 3*2^(d+2) ≤ total A (fun b => 1 + isPair (axis (tail b) i)) +
      total M (fun b => 1 + isPair (axis (tail b) i)) := slot lo h i.succ.succ.succ
  have e := sumI_mono step
  rw [constant,sumI_add,sumI_swap,sumI_swap] at e
  simp only [sumI_add,constant,Nat.mul_one,sumI_pairs] at e
  exact e

private def moment (b : Box d) := census 1 1 (fun x => stars x * oddHit x b)

private theorem four (b : Box (d+1)) (x : Window d) :
    let F := fun u => stars (d:=d+1) (u,x) * oddHit (d:=d+1) (u,x) b
    1 * F none + 1 * (F (some 0) + F (some 1) + F (some 2)) =
    2 * (stars x * oddHit x b.2) + (1 - isPair b.1) * oddHit x b.2 := by
  dsimp only
  have e : 2 * vol x b.2 % 2 = 0 := by omega
  cases s : b.1 with
  | one a | omitOne a =>
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by clear s;revert a;decide
    rcases ha with h|h|h <;> rw [h] <;>
      simp [stars,oddHit,vol,overlap,s,h,Side.hit,isPair,e,Nat.add_mul] <;> omega

private theorem oneBox (b : Box d) :
    2 * moment b + 2^d * (d + pairs b) = 2 * d * 2^d := by
  induction d with
  | zero => rfl
  | succ n ih =>
    have e : moment b = 2*moment b.2 + (1 - isPair b.1)*2^n := by
      rw [moment,census]
      rw [funext (four b),census_add,census_mul,census_mul,odd_count]
      rfl
    rw [e,Nat.pow_succ]
    have := ih b.2
    cases s : b.1 <;> simp only [isPair,pairs,s] <;> grind

theorem tailMoment (A : List (Box (d+3))) :
    2*census 1 1 (fun x => stars x * marked A (tailVol x)) +
      2^d*massTail A = 2*d*2^d*A.length := by
  induction A with
  | nil => simp [marked,massTail,census_const]
  | cons b L ih =>
    have e (x : Window d) :
        stars x * marked (b::L) (tailVol x) =
        stars x * oddHit x (tail b) + stars x * marked L (tailVol x) := by
      simp only [marked,total_cons,Nat.mul_add];rfl
    have m : massTail (b::L) = d + pairs (tail b) + massTail L := total_cons _ _ _
    simp only [e,census_add,m,List.length_cons,Nat.mul_add,Nat.mul_succ]
    have g := oneBox (tail b)
    unfold moment at g
    rw [Nat.mul_add] at g
    omega

theorem faceBound {A M : List (Box (d+3))} (lo : Floor (d+2)) (h : Mixed A M) :
    12*d*(4^d)+2*census 1 1 (fun x : Window d => stars x * qty A M x) ≤
    2*d*2^d*(A.length+M.length) := by
  have t := Nat.mul_le_mul_left (2^d) (axisBudget lo h)
  have e : 2^d * (d * (3 * 2^(d+2))) = 12*d*4^d := by
    rw [Nat.pow_add,show 4^d = 2^d*2^d from Nat.mul_pow 2 2 d]
    grind
  rw [e,Nat.mul_add] at t
  rw [Nat.mul_add  _ A.length,←tailMoment A,←tailMoment M]
  simp only [qty,data,Nat.mul_add,census_add]
  omega

end Ternary.GaleTie
