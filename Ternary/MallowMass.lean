import Ternary.ActiveFiveMixed
import Ternary.XylemLoop
import Ternary.YarrowPass

/-! Rigidity at minimum volume for residue-two covers. Slicing works without a multiplicity upper bound. -/
namespace Ternary.Mallow
open Lower Chart Joint Support Xylem Wren
open Active (Modular)
set_option maxHeartbeats 4200000
set_option maxRecDepth 4096

variable {d : Nat} {L : List (Box d)}

def sky : (n : Nat) → Window n
  | 0 => ()
  | n+1 => (none, sky n)

theorem sky_volume (x : Box d) : vol (sky d) x = 2^pairs x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change (x.1.hit 0 + x.1.hit 1 + x.1.hit 2) * vol (sky d) x.2 = _
    rw [side_mass,ih]
    cases e : x.1 <;> simp [pairs,e,isPair,Nat.pow_succ,Nat.mul_comm]

theorem residue (h : Modular L) : total L (fun x => 2^pairs x) % 4 = 2 := by
  rw [show (fun x : Box d => 2^pairs x) = vol (sky d) from (funext sky_volume).symm]
  exact h (sky d)

theorem split_volume (L : List (Box (d+1))) (i : Fin (d+1)) :
    sum3 (fun v => total (restrictList L i v) (fun b => 2^pairs b)) =
    total L (fun b => 2^pairs b) := by
  simp only [sum3,restrict_total,← total_plus,← Nat.add_mul,side_mass]
  apply congrArg (total L)
  funext x
  rw [pairs_shrink x i,Nat.pow_add,Nat.mul_comm]
  cases axis x i <;> rfl

theorem at_min (h : Modular L) (e : total L (fun x => 2^pairs x) = 2*3^d) : Double L := by
  induction d with
  | zero =>
    intro p
    exact e
  | succ d ih =>
    have hb (v : Fin 3) := Active.Modular.volume (Active.Modular.restrict h 0 v)
    have hs := split_volume L 0
    rw [e,Nat.pow_succ,sum3] at hs
    have ex (v : Fin 3) : Double (restrictList L 0 v) := by
      apply ih (Active.Modular.restrict h 0 v)
      have := hb 0; have := hb 1; have := hb 2
      rcases (show v=0 ∨ v=1 ∨ v=2 by omega) with rfl|rfl|rfl <;> omega
    intro p
    have hp := ex p.1 p.2
    change total (restrictList L 0 p.1) (fun b => hit b p.2) = 2 at hp
    rw [restrict_total] at hp
    cases d <;> exact hp

theorem child_extra {L : List (Box (d+1))} (h : Modular L) (bad : ¬Double L)
    (i : Fin (d+1)) : ∃ v, ¬Double (restrictList L i v) := by
  apply Classical.byContradiction
  intro no
  have hc (v : Fin 3) : Double (restrictList L i v) :=
    Classical.byContradiction fun e => no ⟨v,e⟩
  apply bad
  apply at_min h
  rw [← split_volume L i, sum3,volume (hc 0),volume (hc 1),volume (hc 2),Nat.pow_succ]
  omega

private theorem plain_mod (L : List (Box d)) :
    total L (fun x => 2^pairs x) % 4 = (C L 0 + 2*C L 1) % 4 := by
  unfold C
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [total_cons]
    match pairs x with
    | 0 => simp; omega
    | 1 => simp; omega
    | k+2 => simp [Nat.pow_add]; omega

theorem low (h : Modular L) : (C L 0 + 2*C L 1) % 4 = 2 := by
  rw [← plain_mod]; exact residue h

theorem even0 (h : Modular L) : C L 0 % 2 = 0 := by
  have := low h; omega

theorem not_one (h : Modular L) (ha : C L 0 = 0) (i : Fin d) : Xi L i ≠ 1 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have hs := empty_faces L i
    simp only [sum3] at hs
    have aux (v : Fin 3) := And.intro (one_cut L i v) (even0 (Active.Modular.restrict h i v))
    have := aux 0; have := aux 1; have := aux 2
    omega

/-- The same lift as for ordinary double covers, but with modular children. -/
theorem lift {d : Nat} (f : Nat → Nat) (b : Nat)
    (child : ∀ A : List (Box d), Modular A → b ≤ total A (fun x => f (pairs x)))
    {L : List (Box (d+1))} (h : Modular L) :
    3*(d+1)*b ≤ total L (fun x => (d+1-pairs x)*f (pairs x)+2*pairs x*f (pairs x-1)) := by
  rw [← Yarrow.sections]
  have aux (i : Fin (d+1)) : 3*b ≤ sum3 (fun v =>
      total (restrictList L i v) (fun x => f (pairs x))) := by
    have h' (v : Fin 3) := child _ (Active.Modular.restrict h i v)
    have := h' 0; have := h' 1; have := h' 2
    simp only [sum3]; omega
  have hc (n k : Nat) : sumI (fun _ : Fin n => k) = n*k := by
    induction n with
    | zero => simp [sumI]
    | succ n ih => rw [sumI,ih,Nat.succ_mul,Nat.add_comm]
  have := sumI_mono aux
  rwa [hc, ← Nat.mul_assoc,Nat.mul_comm (d+1)] at this

end Ternary.Mallow
