import Ternary.OrioleComplete

/-! Proper boxes on lists of named axes; mixed completions without a size cap. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

abbrev Crate := Nat → Side
abbrev Cargo := List Crate

def lit : Ax → Crate → W → Nat
  | [], _, _ => 1
  | i::J, b, t => (b i).hit (t i) * lit J b t

def visits (I : Ax) (M : Cargo) (t : W) := total M fun b => lit I b t

def Fits (I : Ax) (L : Fam) (M : Cargo) :=
  ∀ t, freq I L t + 2*visits I M t = 2

def span : Side → Nat
  | .one _ => 1
  | .omitOne _ => 2

def bulk : Ax → Crate → Nat
  | [], _ => 1
  | i::J, b => span (b i) * bulk J b

def pairBox (w : W) : Crate := fun i => .omitOne (w i)

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

theorem lit_pair (I : Ax) (x t : W) : lit I (pairBox x) t = hitOn I x t := by
  induction I with
  | nil => rfl
  | cons i J ih => by_cases e : x i = t i <;> simp [lit,pairBox,hitOn,Side.hit,e,ih,Ne.symm]

theorem lit_bit (I : Ax) (b : Crate) (t : W) : lit I b t = 0 ∨ lit I b t = 1 := by
  induction I with
  | nil => exact .inr rfl
  | cons i J ih =>
    have a : (b i).hit (t i) = 0 ∨ (b i).hit (t i) = 1 := by
      cases b i <;> simp only [Side.hit] <;> split <;> simp
    rcases a with e|e <;> simp [lit,e,ih]

theorem lit_perm (p : I.Perm J) (b : Crate) (t : W) : lit I b t = lit J b t := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [lit,ih]
  | swap => simp only [lit,Nat.mul_left_comm]
  | trans _ _ ih ig => exact ih.trans ig

theorem bulk_perm (p : I.Perm J) (b : Crate) : bulk I b = bulk J b := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [bulk,ih]
  | swap => simp only [bulk,Nat.mul_left_comm]
  | trans _ _ ih ig => exact ih.trans ig

theorem lit_append (J K : Ax) (b : Crate) (t : W) :
    lit (J++K) b t = lit J b t * lit K b t := by
  induction J <;> simp_all [lit,Nat.mul_assoc]

theorem bulk_append (J K : Ax) (b : Crate) :
    bulk (J++K) b = bulk J b * bulk K b := by
  induction J <;> simp_all [bulk,Nat.mul_assoc]

theorem visits_perm (p : I.Perm J) (M : Cargo) (t : W) : visits I M t = visits J M t :=
  total_eq fun _ _ => lit_perm p _ _

theorem Fits.permute (h : Fits I L M) (p : I.Perm J) : Fits J L M := by
  intro t;rw [←freq_perm p,←visits_perm p];exact h t

theorem Fits.valid (h : Fits I L M) : Valid I L := fun t => by have := h t;omega

theorem attended (hb : b ∈ M) (I : Ax) (t : W) : lit I b t ≤ visits I M t := by
  induction M with
  | nil => contradiction
  | cons a A ih =>
    change _ ≤ lit I a t + visits I A t
    rcases List.mem_cons.mp hb with rfl|p
    · omega
    · have := ih p;omega

end Ternary.Pipit
