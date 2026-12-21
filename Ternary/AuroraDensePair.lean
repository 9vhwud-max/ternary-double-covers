import Ternary.AuroraDenseAxis

/-! Correlation of singleton sides on two distinct components. -/
namespace Ternary.AuroraDense
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Chart Lower SupportCode Surge
open scoped Classical
variable {n d : Nat}

variable {i j : Fin d}

def flag (b : Box d) (i : Fin d) := 1 - isPair (axis b i)

def joint (L : List (Box d)) (i j : Fin d) :=
  total L (fun b => flag b i * flag b j)

theorem single_eq (L : List (Box (n+1))) (i : Fin (n+1)) :
    singles L i = total L (fun b => flag b i) := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    have s : ∀ a, overlap none (.one a) = 1 := by decide
    have p : ∀ a, overlap none (.omitOne a) = 2 := by decide
    unfold singles oddSlice at ih ⊢
    cases e : axis b i <;> simp [flag,e,total_cons,isPair,s,p,ih,Nat.add_comm]

private theorem twice (e : i ≠ j) (P : Fin d → Prop) (eq : ∀ k, P k ↔ k=i ∨ k=j) (f : Fin d → Nat) :
    sumI (fun k => if P k then f k else 0) = f i + f j := by
  have a (k) : (if P k then f k else 0) =
      f i * (if k=i then 1 else 0) + f j * (if k=j then 1 else 0) := by
    simp only [eq]
    by_cases r : k=i
    · simp [r,e]
    by_cases t : k=j
    · simp [t,Ne.symm e]
    simp [t,r]
  rw [funext a,sumI_add,sumI_mul,sumI_mul,sumI_delta,sumI_delta,Nat.mul_one,Nat.mul_one]

theorem pair_cost (e : i ≠ j) (b : Box d) :
    cost (fun k => k=i ∨ k=j) b + 2*(flag b i + flag b j) = 4 + flag b i * flag b j := by
  unfold cost exponent flag
  rw [twice e (fun k => k=i ∨ k=j) (fun _ => Iff.rfl)]
  cases axis b i <;> cases axis b j <;> rfl

variable {L : List (Box (n+2))} {a b : Fin (n+2)}

def HitsTwo (L : List (Box d)) (i j : Fin d) :=
  ∀ r, sumI (component L r) = 5 → component L r i = 1 ∨ component L r j = 1

theorem pair (h : Double L) (w : Five L) (e : a ≠ b) (c : HitsTwo L a b) :
    9*(2^n+1) + 2*(singles L a + singles L b) ≤ 4*L.length + joint L a b := by
  let M := fun r => r=a ∨ r=b
  have l : size M = 2 := twice e M (fun _ => Iff.rfl) (fun _ => 1)
  have t := transversal (M:=M) h w (by
    intro j s
    rcases c j s with p|p
    · exact ⟨a,Or.inl rfl,p⟩
    exact ⟨b,Or.inr rfl,p⟩)
  rw [l,show n+2-2=n by omega,show (3:Nat)^2=9 by decide] at t
  have g := congrArg (total L) (funext (pair_cost e))
  rw [total_plus,total_scale,total_plus,total_plus,total_const] at g
  unfold joint
  rw [single_eq,single_eq]
  exact Nat.le_trans (Nat.add_le_add t (Nat.le_refl _)) (Nat.le_of_eq g)

theorem pair_test (h : Double L) (w : Five L) (e : a ≠ b) (c : HitsTwo L a b)
    (many : 7*2^n + joint L a b ≤ 2*(singles L a + singles L b)+8) :
    2^(n+2) < L.length := by
  have := pair h w e c
  rw [Nat.pow_add];omega

end Ternary.AuroraDense
