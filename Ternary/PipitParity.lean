import Ternary.PipitSubsets

/-! Even-subset accounting by a two-state recurrence. -/
namespace Ternary.Pipit
open Lower Chart FiberPair Junco Tilia Oriole
set_option maxHeartbeats 5200000
set_option maxRecDepth 4096

variable {I J K E H : Ax} {L A B : Fam} {M N : Cargo} {i : Nat} {x y t : W} {b : Crate}

def evens (f : Ax → Nat) (E : Ax) := if E.length%2=0 then f E else 0

theorem recurrence (i : Nat) (I : Ax) (f g : Ax → Nat) (a b : Nat)
    (p : ∀ E ∈ parts I, f E = a*g E) (q : ∀ E ∈ parts I, f (i::E) = b*g E) :
    total (parts (i::I)) f = (a+b)*total (parts I) g ∧
    total (parts (i::I)) (evens f) + b*total (parts I) (evens g) =
      a*total (parts I) (evens g) + b*total (parts I) g := by
  constructor
  · rw [parts_cons,Nat.add_mul,←total_scale,←total_scale,total_eq p,total_eq q]
  · rw [parts_cons,←total_scale,←total_scale,←total_scale,←total_plus,←total_plus,←total_plus]
    apply total_eq
    intro E h
    unfold evens
    rw [List.length_cons,p E h,q E h]
    split <;> split <;> first | omega | grind

def allowance (I E : Ax) := 3^(I.length-E.length)

theorem baselines (I : Ax) :
    total (parts I) (allowance I) = 4^I.length ∧
    2*total (parts I) (evens (allowance I)) = 4^I.length + 2^I.length := by
  induction I with
  | nil => exact ⟨rfl,rfl⟩
  | cons i I ih =>
    have a (E) (h : E ∈ parts I) : allowance (i::I) E = 3*allowance I E := by
      have l := (part_sub h).length_le
      unfold allowance
      rw [List.length_cons,show I.length+1 - E.length = I.length - E.length+1 by omega,
        Nat.pow_succ']
    have b (E) (_ : E ∈ parts I) : allowance (i::I) (i::E) = 1*allowance I E := by
      simp [allowance]
    have z := recurrence i I _ _ 3 1 a b
    rw [List.length_cons,Nat.pow_succ,Nat.pow_succ]
    omega

def price (I : Ax) (b : Crate) (E : Ax) := bulk I b * (bulk E b%2)
def Broad (I : Ax) (b : Crate) := ∀ i ∈ I, ∃ a, b i = .omitOne a

theorem prices (I : Ax) (b : Crate) :
    total (parts I) (price I b) = 2^I.length ∧
    (¬ Broad I b → 2*total (parts I) (evens (price I b)) = 2^I.length) := by
  induction I with
  | nil => exact ⟨rfl,fun p => False.elim (p (by simp [Broad]))⟩
  | cons i I ih =>
    have p (E) (_ : E ∈ parts I) :
        price (i::I) b E = span (b i)*price I b E := by
      simp [price,bulk,Nat.mul_assoc]
    cases e : b i with
    | one a =>
      have q (E) (_ : E ∈ parts I) : price (i::I) b (i::E) = 1*price I b E := by
        simp [price,bulk,e,span]
      have z := recurrence i I _ _ _ 1 p q
      rw [e,span] at z
      rw [List.length_cons,Nat.pow_succ];omega
    | omitOne a =>
      have q (E) (_ : E ∈ parts I) : price (i::I) b (i::E) = 0*price I b E := by
        simp [price,bulk,e,span]
      have z := recurrence i I _ _ _ 0 p q
      rw [e,span] at z
      have h : Broad I b → Broad (i::I) b := by
        intro v j hj
        rcases List.mem_cons.mp hj with rfl|m
        · exact ⟨a,e⟩
        · exact v j m
      rw [List.length_cons,Nat.pow_succ]
      constructor
      · omega
      intro no
      have := ih.2 (fun v => no (h v));omega

end Ternary.Pipit
