import Ternary.KitePacking
import Ternary.Jade

/-! Combine the incidence budget with simultaneous coding, before
projecting. All-ordinary rows are charged separately. -/
namespace Ternary.Kite
open Lower Chart DawnMix CometCore CometInd HaloAxis Beacon Active
set_option maxHeartbeats 2900000
variable {d : Nat} {A M : List (Box d)}

/-- A sublist needs to be bounded by the ambient mask count, not to
satisfy any equation by itself. -/
theorem subEnergy {W : List (Box d)}
    (le : ∀ x, count W x ≤ count M x) {p : Nat} (cap : ∀ x, count M x ≤ p+1) :
    Iris.energy W ≤ 2^d*W.length+p*risk M := by
  have atX (x) : count W x * count W x ≤ count W x + p*(shared M x*count M x) := by
    have := le x
    have u := cap x
    unfold shared
    split
    · have := Nat.mul_le_mul (Nat.le_trans (le x) u) (Nat.le_refl (count W x))
      have := Nat.mul_le_mul_left p (le x)
      rw [Nat.one_mul];grind
    · rcases (show count W x=0 ∨ count W x=1 by omega) with t|t <;> simp [t]
  have v := census_mono 1 1 atX
  rw [census_add,census_mul,census_count,←book] at v
  exact v

theorem masks (h : Mixed A M) {r a : Nat} (le : a ≤ d)
    (w : 2*(d-a) < 3*(r+1)) :
    Iris.energy M ≤ 2^d*M.length+
      (3^a*(3*(r+1))+(out M r).length-1)*risk M :=
  subEnergy (fun _ => Nat.le_refl _) (fun x => by have := ceiling h le w x;omega)

private theorem localSum (s a m p : Nat) (u : a ≤ s) (v : m ≤ p+1) :
    (a+m)*(a+m) ≤ m+(s+2)*a + (p+2*s)*((if 2 ≤ m then 1 else 0)*m) := by
  have := Nat.mul_le_mul_right a u
  split
  · have := Nat.mul_le_mul_right m u
    have := Nat.mul_le_mul_right m v
    grind
  · rcases (show m=0 ∨ m=1 by omega) with e|e <;> rw [e] <;> grind

theorem jointEnergy (h : Mixed A M) {r a : Nat} (le : a ≤ d)
    (w : 2*(d-a) < 3*(r+1)) :
    Iris.energy (A++M) ≤ 2^d*M.length+(A.length+2)*(2^d*A.length)+
      (3^a*(3*(r+1))+(out M r).length-1+2*A.length)*risk M := by
  let p := 3^a*(3*(r+1))+(out M r).length-1
  have k (x) : count (A++M) x * count (A++M) x ≤ count M x+(A.length+2)*count A x+
      (p+2*A.length)*(shared M x*count M x) := by
    have e : count (A++M) x = count A x+count M x := by simp [count,total]
    rw [e]
    exact localSum _ _ _ _ (card A x) (by unfold p;have := ceiling h le w x;omega)
  have z := census_mono 1 1 k
  rw [census_add,census_add,census_mul,census_mul,census_count,census_count,←book] at z
  exact z

/-- A de-normalized bound containing only the true ordinary graph,
the list sizes and the integer code parameters. -/
theorem priced (h : Mixed A M) {g : Nat} (e : A.length+M.length+g ≤ 2^d)
    {r a : Nat} (le : a ≤ d) (w : 2*(d-a) < 3*(r+1))
    {B : Nat} (slack : CometInd.edges A ≤ 2*A.length+3*g+B) :
    4*Iris.energy (A++M) ≤ 4*(2^d*M.length+(A.length+2)*(2^d*A.length))+
      (2*(3^a*(3*(r+1))+2*A.length)+2^r*B)*(2^d*B) := by
  have x := budget h e
  have y := discarded h e r
  have v := Nat.mul_le_mul_left (2^d) slack
  have t := Nat.mul_le_mul_left (2^r) slack
  simp only [Nat.mul_add] at v t x y
  have k : 2*risk M ≤ 2^d*B := by omega
  have j : 2*(out M r).length ≤ 2^r*B := by omega
  have m := Nat.mul_le_mul
    (show 2*(3^a*(3*(r+1))+(out M r).length-1+2*A.length) ≤
      2*(3^a*(3*(r+1))+2*A.length)+2^r*B by omega) k
  have b := jointEnergy h le w
  rw [show 2*(3^a*(3*(r+1))+(out M r).length-1+2*A.length)*(2*risk M) =
    4*((3^a*(3*(r+1))+(out M r).length-1+2*A.length)*risk M) by
      rw [show 4=2*2 by rfl];ac_rfl] at m
  omega

variable {X Y W R N : List (Box (d+3))}

theorem prefixCap (h : Mixed X Y) {g : Nat} (e : X.length+Y.length+g ≤ 2^(d+3))
    {r a : Nat} (le : a ≤ d+3) (w : 2*(d+3-a) < 3*(r+1))
    {B : Nat} (slack : CometInd.edges X ≤ 2*X.length+3*g+B)
    (i : Fin (d+3)) (j : Fin (d+2)) (k : Fin (d+1)) :
    4*Iris.energy (Iris.project (X++Y) i j k) ≤
      4*(2^(d+3)*Y.length+(X.length+2)*(2^(d+3)*X.length))+
      (2*(3^a*(3*(r+1))+2*X.length)+2^r*B)*(2^(d+3)*B) :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Iris.sandwich _ i j k).1) (priced h e le w slack)

theorem peeled (h : Mixed X Y) (t : Jade.Peel Y W R N)
    {r a : Nat} (le : a ≤ d+3) (w : 2*(d+3-a) < 3*(r+1)) :
    HaloClip.overlapMass W [] ≤ 2^(d+3)*W.length +
      (3^a*(3*(r+1))+(out Y r).length-1)*risk Y := by
  have q := (Iris.prefixMass W []).1
  rw [List.append_nil] at q
  refine Nat.le_trans q (subEnergy (M:=Y) ?_ (fun x => by have := ceiling h le w x;omega))
  intro x
  have c : count Y x=count W x+(count R x+count N x) := by
    simpa [count,total] using IrisTrim.permTotal t.perm (SupportCode.oddHit x)
  omega

end Ternary.Kite
