import Ternary.EmberLedger

/-! A mixed first violation must defeat all combinations of local
certificates, including the actual overlap graphs of the exterior. -/
namespace Ternary.EmberLedger
open Lower Chart DawnMix EmberPattern CometCore
set_option maxHeartbeats 2400000
variable {d : Nat} {A S M : List (Box (d+3))}

def piece (L : List (Box (d+3))) (i j k : I) :=
  face k (face j (face i L))

theorem lengths (L : List (Box (d+3))) :
    cube (fun i j k => (piece L i j k).length) = DawnMix.cost L := by
  have a (B : List (Box (d+1))) :
      tri (fun k => (face k B).length) = total B (fun b => size b.1) := by
    have t := priceFace B (fun _ => 1)
    simpa only [total_const,Nat.one_mul,Nat.mul_one] using t
  simp only [piece,cube,a,priceFace,price,Nat.mul_assoc]

def residual (S M : List (Box (d+3))) (i j k : I) (t : Point d) :=
  tally (piece S i j k) t + 2*tally (piece M i j k) t

theorem accounting (S M : List (Box (d+3))) :
    fee S M = cube (fun i j k => census 1 1 (charge (residual S M i j k))) := by
  have a (x : Window d) : residualFee S M x =
      cube (fun i j k => charge (residual S M i j k) x) := by
    have pm (L : List (Box (d+3))) (i j k : I) (t : Point d) :
        tally (piece L i j k) t = tally L (i,j,k,t) := by
      exact (faceMass k (face j (face i L)) t).trans
        ((faceMass j (face i L) (k,t)).trans (faceMass i L (j,k,t)))
    unfold residualFee charge residual
    simp only [pm,mass_add,mass_mul,projectedTrace]
  rw [fee,funext a]
  simp only [cube,tri,census_add]

theorem scale (r : Nat) (u : Array3) :
    cube (fun i j k => r * u i j k) = r * cube u := by
  simp only [cube,tri,Nat.mul_add]

theorem jointPrice (h : Mixed (A++S) M) (p : Pairs A)
    {q : Array3} (v : ∀ i j k, Pays (residual S M i j k) (q i j k)) :
    54*2^d ≤ 6*A.length + cube q := by
  have b := monotone v
  rw [scale,scale,←accounting] at b
  have a := globalFee h p
  rw [show 4^d = 2^d*2^d by rw [←Nat.mul_pow]] at a
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos d)
  rw [Nat.mul_add,Nat.mul_left_comm (2^d) 6]
  rw [show 2^d * (54*2^d) = 6*(9*(2^d*2^d)) by grind]
  rw [Nat.mul_comm (2^d) A.length] at a ⊢
  omega

theorem deficit (h : Mixed (A++S) M) (p : Pairs A)
    {q : Array3} (v : ∀ i j k, Pays (residual S M i j k) (q i j k))
    {g : Nat} (u : (A++S).length + M.length + g = 2^(d+3)) :
    6*(S.length + M.length + 2^d + g) ≤ cube q := by
  have a := jointPrice h p v
  rw [List.length_append,Nat.pow_add] at u;omega

noncomputable def links (S : List (Box (d+3))) :=
  cube fun i j k => CometInd.edges (piece S i j k)

theorem edgePrice (h : Mixed (A++S) M) (p : Pairs A)
    (closed : ∀ i j k, Twice (piece S i j k)) :
    27*2^d ≤ 3*A.length + DawnMix.cost S + links S + 3*DawnMix.cost M := by
  let r := fun i j k => (piece S i j k).length
  let e := fun i j k => CometInd.edges (piece S i j k)
  let m := fun i j k => (piece M i j k).length
  have v (i j k) : Pays (residual S M i j k) (2*(r i j k + e i j k)+6*m i j k) :=
    combine (graph (closed i j k)) (masks (piece M i j k)) (Or.inl fun t => rfl)
  have w := jointPrice h p v
  rw [cubeAdd,scale,cubeAdd,scale] at w
  unfold r m at w
  rw [lengths,lengths] at w
  change 27*2^d ≤ _ + cube e + _
  omega

theorem sparse (h : Mixed (A++S) M) (p : Pairs A)
    (s : Points S) (m : Points M) (closed : ∀ i j k, Twice (piece S i j k))
    (budget : links S ≤ 2*S.length+3*2^d) :
    2^(d+3) ≤ (A++S).length + M.length := by
  have a := edgePrice h p closed
  rw [pointPrice s,pointPrice m] at a
  rw [List.length_append,Nat.pow_add];omega

end Ternary.EmberLedger
