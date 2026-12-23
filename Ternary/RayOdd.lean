import Ternary.RayFaces

/-! The near-optimal dyadic profile at nineteen occurrences would
have a number of varying coordinates strictly between six and seven. -/
namespace Ternary.Ray
open Lower Chart DawnMix CometCore HaloAxis KiteFace SupportCode Beacon CometInd
open Active Active.Refine.Foot.Offset.Carrier
open NovaDistance
set_option maxHeartbeats 3400000
variable {d : Nat} {A : List (Box d)}

theorem classSize {A : List (Box (d+1))} (h : Twice A) (p : Pairs A)
    (s : A.length=19) (small : strength A ≤ 6*2^(d+1)) (i : Fin (d+1)) (v : Fin 3) :
    (hue A i v).length ≤ 8 ∨ (hue A i v).length=19 := by
  have t := cost h p i v
  dsimp only at t
  have e := LimeHue.complement i (p i) v
  let n := (restrictList A i v).length
  have q : 32*n+2*n ≤ 3*(n*n)+24 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (d+1))
    rw [Nat.mul_add _ _ 24,Nat.mul_comm _ 24];unfold n;omega
  by_cases k : 0 < n ∧ n ≤ 10
  · have u : 3*(n*n)+24 < 32*n+2*n :=
      (by decide +kernel : ∀ v : Fin 11, 0<v.val → 3*(v.val*v.val)+24 < 32*v.val+2*v.val)
        ⟨n,by omega⟩ k.1
    omega
  unfold n at k;omega

private theorem sizes (a b c : Nat) (t : a+b+c=19)
    (x : a ≤ 8 ∨ a=19) (y : b ≤ 8 ∨ b=19) (z : c ≤ 8 ∨ c=19) :
    a*b+a*c+b*c=0 ∨ 112 ≤ a*b+a*c+b*c ∧ a*b+a*c+b*c ≤ 120 := by
  by_cases k : a≤8 ∧ b≤8 ∧ c≤8
  · right
    exact (by decide +kernel : ∀ i j l : Fin 9, i.val+j.val+l.val=19 →
      112 ≤ i.val*j.val+i.val*l.val+j.val*l.val ∧ i.val*j.val+i.val*l.val+j.val*l.val ≤ 120)
        ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ t
  left
  rcases (show (a=0 ∧ b=0) ∨ (a=0 ∧ c=0) ∨ (b=0 ∧ c=0) by omega) with u|u|u <;>
    simp [u.1,u.2]

theorem axisCost (h : Twice A) (p : Pairs A) (s : A.length=19)
    (small : strength A ≤ 6*2^d) (i : Fin d) :
    112*widthAt A i ≤ duos A (delta i) ∧ duos A (delta i) ≤ 120*widthAt A i := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    have t := tallies i (p i)
    rw [s] at t
    dsimp only [sum3] at t
    have y := classSize h p s small i
    have k := sizes _ _ _ t (y 0) (y 1) (y 2)
    have e := cross i (p i)
    dsimp only at e
    unfold widthAt;split <;> omega

theorem odd (h : Twice A) (p : Pairs A) (s : A.length=19) :
    2*CometCore.weight A < 45*2^d := by
  apply Nat.lt_of_not_ge;intro big
  have small := allowed h p s big
  have ax := axisCost h p s small
  have l := sumI_mono (fun i => (ax i).1)
  have u := sumI_mono (fun i => (ax i).2)
  rw [sumI_mul,←totalDistance] at l u
  have t := interval h p s small
  unfold dims at t;omega

theorem booked (h : Twice A) (p : Pairs A) : Quartz.booked A=2*CometCore.weight A := by
  unfold Quartz.booked CometCore.weight
  rw [←census_mul]
  apply congrArg (census 1 1)
  funext x
  unfold Quartz.budget
  rcases NovaPoint.marks h p x with e|e
  · rw [e];simp
  have u : carry A x=0 := by
    have y (i) : term A x i=0 := by
      unfold term;split
      · next s =>
        obtain ⟨c,k,q⟩ := witness (show total A (oddHit x)≠0 by change count A x≠0;omega)
        obtain ⟨v,w⟩ := p i c k
        obtain ⟨r,z⟩ := Active.factor x c i
        specialize z (axis x i)
        rw [put_back,s,w,show overlap none (.omitOne v)=2 from (by decide : ∀ v, overlap none (.omitOne v)=2) v] at z
        unfold oddHit at q;omega
      rfl
    rw [carry,show term A x = (fun _ => 0) from funext y,sumI_zero]
  have := Quartz.mod4 A x
  rw [e,ite_eq_right (by decide : ¬(2:Nat)=0)]
  unfold CometCore.bit;omega

end Ternary.Ray
