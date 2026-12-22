import Ternary.FlarePickAlpha

/-! First mixed failure, with an arbitrary mask list and three pair
coordinates shared by all ordinary occurrences. -/
namespace Ternary.FlarePick
open Lower Chart DawnMix EmberPattern
set_option maxHeartbeats 1600000
variable {d : Nat} {B N : List (Box (d+3))}

def shift (b : Box (d+3)) : Box (d+3) := (b.2.1,b.2.2.1,b.1,b.2.2.2)

theorem rotate (h : Mixed B N) : Mixed (B.map shift) (N.map shift) := by
  intro t;obtain ⟨i,j,k,x⟩ := t
  have a (L : List (Box (d+3))) : tally (L.map shift) (i,j,k,x) = tally L (k,i,j,x) := by
    induction L with
    | nil => rfl
    | cons b L ih =>
      simp only [tally,List.map_cons,List.sum_cons] at *
      rw [ih]
      simp only [shift,hit];ac_rfl
  rw [a,a];exact h _

private theorem perm (p : Pairs B) : Pairs (B.map shift) := by
  intro b e
  obtain ⟨c,r,rfl⟩ := List.mem_map.mp e
  have a := p c r
  exact ⟨a.2.1,a.2.2,a.1⟩

def debit (L : List (Box (d+3))) := total L fun b => 2-size (first b)

private theorem account (A : List (Box (d+3))) :
    tri (fun i => (face i A).length) + debit A = 2*A.length := by
  have a := priceFace A (fun _ => 1)
  simp only [total_const,Nat.one_mul,Nat.mul_one] at a
  rw [a,debit,←total_plus,←total_const]
  apply congrArg (total A);funext b
  have h : size b.1 ≤ 2 := by
    cases b.1 with
    | one t | omitOne t => revert t;decide
  unfold first;omega

theorem singleBudget (lo : Floor (d+2)) (h : Mixed B N) (p : Pairs B) :
    3*2^(d+2) + debit N ≤ 2*(B.length+N.length) := by
  have e (i : I) : Mixed (face i B) (face i N) := by
    intro t;rw [faceMass,faceMass];exact h _
  have a (i) := lo _ _ (e i)
  have u := account B;have v := account N
  have := a 0;have := a 1;have := a 2
  have w : debit B ≤ 0 := by
    have t := total_le B (fun b => 2-size (first b)) (fun _ => 0) (by
      intro b z;rw [first,(p b z).1];decide)
    rw [total_const,Nat.zero_mul] at t;exact t
  simp only [tri] at u v;omega

theorem alphaBudget (lo : Floor (d+2)) (h : Mixed B N) (p : Pairs B) :
    36*2^d + alpha N ≤ 6*(B.length+N.length) := by
  have e : alpha N = debit N + debit (N.map shift) + debit ((N.map shift).map shift) := by
    unfold alpha debit
    clear h
    induction N with
    | nil => rfl
    | cons b N ih =>
      rw [List.map_cons,List.map_cons,total_cons,total_cons,total_cons,total_cons]
      rw [ih]
      unfold singles first second third shift
      dsimp only
      ac_rfl
  have a := singleBudget lo h p
  have b := singleBudget lo (rotate h) (perm p)
  have c := singleBudget lo (rotate (rotate h)) (perm (perm p))
  simp only [List.length_map,Nat.pow_add] at a b c
  omega

theorem firstBound (lo : Floor (d+2)) (h : Mixed B N) (p : Pairs B) :
    39*2^d + free N ≤ 5*(B.length+N.length) := by
  have := combinedGlobal h p
  have := alphaBudget lo h p
  have := counts N
  omega

theorem gap (lo : Floor (d+2)) (h : Mixed B N) (p : Pairs B)
    {g : Nat} (e : B.length + N.length + g = 2^(d+3)) :
    5*g + free N ≤ 2^d ∧ B.length + 3*free N + 3*g ≤ 3*2^d := by
  have := firstBound lo h p
  have := (price h p).1
  have := counts N
  rw [Nat.pow_add] at e
  omega

def excess (B N : List (Box (d+3))) :=
  6*(B.length+N.length) - (36*2^d + alpha N)

theorem obstruction (lo : Floor (d+2)) (h : Mixed B N) (p : Pairs B)
    {g : Nat} (e : B.length + N.length + g = 2^(d+3)) :
    15*g + 3*free N + 2*excess B N ≤ 3*2^d ∧
    surplus B + 2^d*(g+free N) ≤ holes B := by
  have a := combinedGlobal h p
  have b := alphaBudget lo h p
  have c := counts N
  have v := (price h p).2
  rw [Nat.pow_add] at e
  constructor
  · unfold excess;omega
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at v
  have y : 2^d*(B.length+plain N) + 2^d*(g+free N) = 8*(2^d*2^d) := by
    rw [←Nat.mul_add,show B.length+plain N+(g+free N)=2^d*8 by omega]
    ac_rfl
  omega

end Ternary.FlarePick
