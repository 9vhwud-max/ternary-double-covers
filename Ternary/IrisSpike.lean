import Ternary.IrisEnergy

/-! Exact covers with very large common-mark counts on every deletion. -/
namespace Ternary.Iris
open Lower Chart SupportCode DawnMix Active Cycle
set_option maxHeartbeats 2500000
variable {b d : Nat}

def spray (L : List (Box d)) :=
  front (.one 0) L ++ front (.one 1) L ++ front (.one 2) L

def gate (P Q : List (Box d)) :=
  front (.one 2) P ++ front (.omitOne 2) Q

theorem countAppend (L K : List (Box d)) (x : Window d) :
    count (L++K) x = count L x + count K x := by simp [count,total]

theorem countFront (s : Side) (L : List (Box d)) (v : Cut) (x : Window d) :
    count (front s L) (v,x) = (overlap v s%2)*count L x := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change oddHit (d:=d+1) (v,x) (s,a) + count (front s L) (v,x) =
      (overlap v s%2)*(oddHit x a+count L x)
    rw [ih,Nat.mul_add]
    congr 1
    change (overlap v s * vol x a)%2 = (overlap v s%2)*(vol x a%2)
    rw [Nat.mul_mod]
    have := Nat.mod_lt (overlap v s) (by decide : (0:Nat)<2)
    have := Nat.mod_lt (vol x a) (by decide : (0:Nat)<2)
    rcases (show overlap v s%2=0 ∨ overlap v s%2=1 by omega) with h|h <;> rw [h] <;> omega

theorem sprayEnergy (L : List (Box d)) : energy (spray L) = 12*energy L := by
  rw [energy,energy,census,←census_mul]
  apply congrArg (census 1 1)
  funext x
  have t (v : Cut) : count (spray L) (v,x) =
      ((overlap v (.one 0)%2 + overlap v (.one 1)%2) + overlap v (.one 2)%2) * count L x := by
    erw [spray,countAppend,countAppend,countFront,countFront,countFront,Nat.add_mul,Nat.add_mul]
  rw [t,t,t,t]
  simp [overlap,Side.hit]
  grind

theorem gateEnergy (P Q : List (Box d)) :
    energy (gate P Q) = 2*energy P+2*energy Q := by
  rw [energy,energy,energy,census,←census_mul,←census_mul,←census_add]
  apply congrArg (census 1 1)
  funext x
  have t (v : Cut) : count (gate P Q) (v,x) =
      (overlap v (.one 2)%2)*count P x + (overlap v (.omitOne 2)%2)*count Q x := by
    erw [gate,countAppend,countFront,countFront]
  rw [t,t,t,t]
  simp [overlap,Side.hit]
  omega

theorem sprayDouble {L : List (Box d)} (h : Double L) : Double (spray L) := by
  intro x
  simp only [spray,count_join,count_front,h x.2]
  generalize x.1 = j
  revert j
  decide

theorem gateDouble {P Q : List (Box d)} (p : Double P) (q : Double Q) :
    Double (gate P Q) := by
  intro x
  simp only [gate,count_join,count_front,p x.2,q x.2]
  generalize x.1 = j
  revert j
  decide

def plain (L : List (Box b)) : (m : Nat) → List (Box (b+m))
  | 0 => L
  | m+1 => gate (plain L m) (plain L m)

def points (L : List (Box b)) : (m : Nat) → List (Box (b+m))
  | 0 => L
  | m+1 => spray (points L m)

def patch (L : List (Box b)) (m : Nat) : (h : Nat) → List (Box (b+m+h))
  | 0 => points L m
  | h+1 => gate (patch L m h) (plain (plain L m) h)

variable {L : List (Box b)}

theorem plainSpec (p : Double L) (m : Nat) :
    Double (plain L m) ∧ (plain L m).length = L.length*2^m := by
  induction m with
  | zero => exact ⟨p,by simp [plain]⟩
  | succ m ih =>
    refine ⟨gateDouble ih.1 ih.1,?_⟩
    simp only [plain,gate,List.length_append,len_front,ih.2,Nat.pow_succ,←Nat.mul_assoc]
    omega

theorem pointSpec (p : Double L) (m : Nat) :
    Double (points L m) ∧ (points L m).length = L.length*3^m ∧
      energy (points L m) = 12^m * energy L := by
  induction m with
  | zero => exact ⟨p,by simp [points]⟩
  | succ m ih =>
    refine ⟨sprayDouble ih.1,?_,?_⟩
    · simp only [points,spray,List.length_append,len_front,ih.2.1,Nat.pow_succ,←Nat.mul_assoc];omega
    rw [points,sprayEnergy,ih.2.2,Nat.pow_succ];ac_rfl

theorem patchSpec (p : Double L) (m h : Nat) :
    Double (patch L m h) ∧
    (patch L m h).length + L.length*2^m = L.length*(2^(m+h)+3^m) ∧
    2^h*12^m*energy L ≤ energy (patch L m h) := by
  induction h with
  | zero =>
    have e := pointSpec p m
    rw [patch,e.2.1,e.2.2]
    exact ⟨e.1,by rw [Nat.mul_add,Nat.add_comm,Nat.add_zero],by simp⟩
  | succ h ih =>
    have u := plainSpec p m
    have t := plainSpec u.1 h
    rw [patch]
    refine ⟨gateDouble ih.1 t.1,?_,?_⟩
    · simp only [gate,List.length_append,len_front,t.2,u.2,Nat.add_succ,Nat.pow_succ,Nat.pow_add]
      have e := ih.2.1;rw [Nat.pow_add] at e;grind
    rw [gateEnergy,Nat.pow_succ]
    have e := ih.2.2
    grind

theorem spike (p : Double L) (m : Nat) :
    Double (patch L m m) ∧
    (patch L m m).length + L.length*2^m = L.length*(4^m+3^m) ∧
    24^m*L.length^2 ≤ energy (patch L m m) := by
  obtain ⟨a,b,c⟩ := patchSpec p m m
  rw [Nat.pow_add,←Nat.mul_pow] at b
  rw [←Nat.mul_pow] at c
  exact ⟨a,b,Nat.le_trans (Nat.mul_le_mul_left _ (floorEnergy L)) c⟩

theorem growth (p : Double L) (m : Nat) :
    3^m * (patch L m m).length^2 ≤ 4*2^m * energy (patch L m m) := by
  obtain ⟨_,w,z⟩ := spike p m
  have a : (patch L m m).length ≤ 2*4^m*L.length := by
    have := Nat.mul_le_mul_left L.length (Nat.pow_le_pow_left (show 3 ≤ 4 by decide) m)
    grind
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left a 2))
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ z)
  have eq : (4^m)^2 = 16^m := by rw [Nat.pow_two,←Nat.mul_pow]
  rw [Nat.mul_pow,Nat.mul_pow,eq]
  have zz : 3^m*16^m = 2^m*24^m := by rw [←Nat.mul_pow,←Nat.mul_pow]
  have := congrArg (fun z => 4*z*L.length^2) zz
  grind

end Ternary.Iris
