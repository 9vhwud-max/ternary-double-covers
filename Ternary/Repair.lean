import Ternary.ActiveFive
import Ternary.StepNine

/-! A parity-width lower bound: repair only the star section and use
unrelaxed bounds on the three ordinary sections. -/
namespace Ternary.Active
open Lower Chart
variable {d : Nat} {L : List (Box (d+1))}

/-- Delete the distinguished pair side, keeping multiplicities. -/
def pairPart (L : List (Box (d+1))) (i : Fin (d+1)) :=
  (L.filter fun b => decide (isPair (axis b i) = 1)).map (fun b => shrink b i)

def Repairs (L : List (Box (d+1))) (i : Fin (d+1)) (R : List (Box d)) : Prop :=
  ∀ p, tally R p % 2 = tally (pairPart L i) p % 2

private theorem parity {f g : Point d → Nat} (e : ∀ p, f p % 2 = g p % 2)
    (c : Window d) : mass c f % 2 = mass c g % 2 := by
  induction d with
  | zero => exact e ()
  | succ n ih =>
    have k (u : Fin 3) := ih (f:=fun p => f (u,p)) (g:=fun p => g (u,p))
      (fun p => e (u,p)) c.2
    cases a : c.1 with
    | none =>
      have := k 0; have := k 1; have := k 2
      simp only [mass,a]; omega
    | some t => simpa only [mass,a] using k t

theorem parts (L : List (Box (d+1))) (i : Fin (d+1)) (c : Window d) :
    total (oddSlice L i none) (vol c) + 2*total (pairPart L i) (vol c) =
      total L (vol (extendAt c i none)) := by
  induction L with
  | nil => simp [oddSlice,pairPart]
  | cons b l ih =>
    have k : (overlap none (axis b i) = 1 ∧ isPair (axis b i) = 0) ∨
      (overlap none (axis b i) = 2 ∧ isPair (axis b i) = 1) := by
      cases axis b i with
      | one v | omitOne v => revert v; decide
    unfold oddSlice pairPart at ih ⊢
    rw [total_cons,oddSlice_vol]
    rcases k with ⟨a,b⟩|⟨a,b⟩ <;>
      simp only [List.filter_cons,a,b,decide_true,ite_true,List.map_cons,total_cons] <;>
      simp <;> omega

theorem repaired (h : Double L) {i : Fin (d+1)} {R : List (Box d)}
    (hr : Repairs L i R) : Modular (oddSlice L i none ++ R ++ R) := by
  intro c
  have e := parity hr c
  rw [mass_tally,mass_tally] at e
  have v := double_mod h (extendAt c i none)
  rw [← parts] at v
  have dup (A : List (Box d)) : total (A ++ R) (vol c) = total A (vol c) + total R (vol c) := by
    simp [total]
  rw [dup,dup]; omega

theorem repair_bound {a b : Nat} (exactPrice : ∀ l : List (Box d), Double l → a ≤ l.length)
    (modPrice : ∀ l : List (Box d), Modular l → b ≤ l.length) (h : Double L)
    {i : Fin (d+1)} {R : List (Box d)} (hr : Repairs L i R) :
    3*a+b ≤ 2*(L.length + R.length) := by
  have s := modPrice _ (repaired h hr)
  simp only [List.length_append] at s
  have hx (v : Fin 3) : a ≤ (oddSlice L i (some v)).length := by
    have e : oddSlice L i (some v) = restrictList L i v := by
      simp only [oddSlice,restrictList,overlap]
      rfl
    rw [e]; exact exactPrice _ (restrict_double h i v)
  have := hx 0; have := hx 1; have := hx 2
  have u := oddSlice_sizes L i
  simp only [sum4,sum3] at u
  omega

theorem nine_repair {L : List (Box 9)} (h : Double L)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) :
    517 ≤ L.length + R.length := by
  have := repair_bound (fun _ => step_eight) (fun _ => Modular.eight) h hr
  omega

theorem nine_complex {L : List (Box 9)} (h : Double L) (small : L.length < 512)
    {i : Fin 9} {R : List (Box 8)} (hr : Repairs L i R) : 6 ≤ R.length := by
  have := nine_repair h hr; omega

end Ternary.Active
