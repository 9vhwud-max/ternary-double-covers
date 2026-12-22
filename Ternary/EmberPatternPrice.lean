import Ternary.EmberPatternTrace
namespace Ternary.EmberPattern
open Lower Chart DawnMix SupportCode
set_option maxHeartbeats 1500000
variable {d : Nat} {A S M : List (Box (d+3))}

private theorem singletonFuel (s t u : Side) (i j k : I) (n : Nat) :
    fuel (s.hit i * t.hit j * u.hit k * n) =
      s.hit i * t.hit j * u.hit k * fuel n := by
  have bit (s : Side) (i : I) : s.hit i = 0 ∨ s.hit i = 1 := by
    cases s with
    | one a | omitOne a => revert a i;decide
  rcases bit s i with e|e <;> rcases bit t j with f|f <;> rcases bit u k with g|g <;>
    simp [e,f,g,show fuel 0 = 0 by rfl]

theorem prefixFuel (b : Box (d+3)) (n : Nat) :
    cube (fun i j k => fuel ((first b).hit i * (second b).hit j * (third b).hit k * n)) =
      prefixSize b * fuel n := by
  simp only [singletonFuel,prefixSize,size,cube,tri,first,second,third]
  grind

theorem charge (S M : List (Box (d+3))) (x : Window d) :
    residualFee S M x ≤ total S (fun b => prefixSize b * fuel (tailVol x b)) +
      total M (fun b => prefixSize b * fuel (2 * tailVol x b)) := by
  induction S with
  | cons b S ih =>
    have h : residualFee (b::S) M x ≤
        prefixSize b * fuel (tailVol x b) + residualFee S M x := by
      rw [residualFee,residualFee,←prefixFuel,←cubeAdd]
      apply monotone; intro i j k
      simp only [tr,arr,total_cons,Nat.add_assoc]
      exact fuelAdd _ _
    rw [total_cons];omega
  | nil =>
    induction M with
    | nil => exact Nat.le_refl 0
    | cons b M ih =>
      have h : residualFee [] (b::M) x ≤
          prefixSize b * fuel (2 * tailVol x b) + residualFee [] M x := by
        rw [residualFee,residualFee,←prefixFuel,←cubeAdd]
        apply monotone;intro i j k
        simp only [tr,arr,total_cons,total_nil,Nat.zero_add,Nat.mul_add]
        rw [Nat.mul_left_comm 2 _ (tailVol x b)]
        exact fuelAdd _ _
      rw [total_cons];omega

theorem fuelOne (b : Box d) :
    2*census 1 1 (fun x => fuel (vol x b)) = (2+pairs b)*2^d := by
  have c : (fun x => Lower.cost (vol x b)) =
      (fun x => 2*fuel (vol x b)+oddHit x b) := by
    funext x;unfold fuel Lower.cost oddHit;grind
  have h := per_box 1 1 b
  rw [weight_uniform (pairs_le b),c,census_add,census_mul,odd_count] at h
  grind

theorem fuelTwo (b : Box d) :
    census 1 1 (fun x => fuel (2*vol x b)) = 2^d := by
  have c : (fun x => fuel (2*vol x b)) = (fun x => oddHit x b) := by
    funext x;unfold fuel oddHit;grind
  rw [c,odd_count]

def debt (S : List (Box (d+3))) := total S fun b => prefixSize b * pairs (tail b)

private theorem sumS (S : List (Box (d+3))) :
    2*census 1 1 (fun x => total S (fun b => prefixSize b*fuel (tailVol x b))) =
    (2*DawnMix.cost S + debt S)*2^d := by
  rw [price,debt]
  induction S with
  | nil => simp [census_const]
  | cons b S ih =>
    simp only [total_cons,census_add,census_mul]
    have a : 2*census 1 1 (fun x => fuel (tailVol x b)) = (2+pairs (tail b))*2^d :=
      fuelOne (tail b)
    rw [Nat.mul_add, Nat.mul_left_comm 2 (prefixSize b),a,ih]
    unfold prefixSize; grind

private theorem sumM (M : List (Box (d+3))) :
    census 1 1 (fun x => total M (fun b => prefixSize b*fuel (2*tailVol x b))) =
    DawnMix.cost M*2^d := by
  rw [price]
  induction M with
  | nil => simp [census_const]
  | cons b M ih =>
    simp only [total_cons,census_add,census_mul]
    have a : census 1 1 (fun x => fuel (2*tailVol x b)) = 2^d := fuelTwo (tail b)
    rw [a,ih,Nat.add_mul]; rfl

theorem allowance (S M : List (Box (d+3))) :
    2*fee S M ≤ (2*(DawnMix.cost S + DawnMix.cost M) + debt S)*2^d := by
  have h := census_mono 1 1 (charge S M)
  rw [census_add,sumM] at h
  have q := Nat.mul_le_mul_left 2 h
  rw [Nat.mul_add, sumS] at q
  unfold fee
  exact Nat.le_trans q (Nat.le_of_eq (by grind))

end Ternary.EmberPattern
