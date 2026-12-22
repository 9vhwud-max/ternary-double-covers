import Ternary.FlareCutEven

/-! A checkerboard sign annihilates every even box trace modulo four
when one omitted pair is absent on each axis. -/
namespace Ternary.LimeChecker
open Lower Chart SupportCode Active CometCore CometInd Beacon
open Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2500000
variable {d : Nat} {A : List (Box d)}

private def sign (v a : Fin 3) : Nat := if a=v then 3 else 1

private def paint : {d : Nat} → (Fin d → Fin 3) → Point d → Nat
  | 0, _, _ => 1
  | _+1, v, x => sign (v 0) x.1 * paint (fun i => v i.succ) x.2

private theorem odd (v : Fin d → Fin 3) (x : Point d) : paint v x % 2 = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [paint,Nat.mul_mod,ih]
    unfold sign;split <;> decide

private def factor (v : Fin 3) (y : Cut) (s : Side) : Nat :=
  match y with
  | none => sign v 0 * s.hit 0 + sign v 1 * s.hit 1 + sign v 2 * s.hit 2
  | some j => sign v j * s.hit j

private theorem zero (v : Fin 3) (y : Cut) (s : Side) (h : s ≠ .omitOne v)
    (e : overlap y s % 2 = 0) : factor v y s % 4 = 0 := by
  cases y with
  | none => cases s with | one i | omitOne i => revert i v;decide
  | some j => cases s with | one i | omitOne i => revert i j v;decide

private theorem vanish (v : Fin d → Fin 3) (x : Window d) (b : Box d)
    (u : ∀ i, axis b i ≠ .omitOne (v i)) (e : vol x b % 2 = 0) :
    mass x (fun t => paint v t * hit b t) % 4 = 0 := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    let w (i : Fin d) := v i.succ
    have a (j : Fin 3) :
        mass x.2 (fun t => paint v (j,t)*hit b (j,t)) =
        (sign (v 0) j*b.1.hit j)*mass x.2 (fun t => paint w t*hit b.2 t) := by
      rw [←mass_mul]
      apply congrArg (mass x.2)
      funext t
      change sign (v 0) j * paint w t * (b.1.hit j * hit b.2 t) = _
      ac_rfl
    have r : mass x (fun t => paint v t*hit b t) =
        factor (v 0) x.1 b.1 * mass x.2 (fun t => paint w t*hit b.2 t) := by
      cases q : x.1 <;> simp only [mass,q,a,factor,Nat.add_mul]
    rw [r,Nat.mul_mod]
    by_cases c : overlap x.1 b.1 % 2 = 0
    · rw [zero (v 0) x.1 b.1 (u 0) c];simp
    have y : vol x.2 b.2 % 2 = 0 := by
      rw [vol,Nat.mul_mod,show overlap x.1 b.1 % 2 = 1 by omega,Nat.one_mul] at e
      omega
    rw [ih w x.2 b.2 (fun i => u i.succ) y];simp

private theorem silent (v : Fin d → Fin 3) (x : Window d)
    (no : ∀ i, ∀ b ∈ A, axis b i ≠ .omitOne (v i)) (e : count A x = 0) :
    mass x (fun t => paint v t * tally A t) % 4 = 0 := by
  induction A with
  | nil =>
    rw [show (fun t => paint v t * tally [] t) = (fun _ => 0) by funext t;simp [tally]]
    exact FlareCut.vanishes x (fun _ => rfl)
  | cons b A ih =>
    have a : vol x b % 2 + count A x = 0 := e
    have r := vanish v x b (fun i => no i b (List.mem_cons_self ..)) (by omega)
    have s := ih (fun i c m => no i c (List.mem_cons_of_mem _ m)) (by omega)
    change mass x (fun t => paint v t * (hit b t + tally A t)) % 4 = 0
    simp only [Nat.mul_add,mass_add]
    omega

theorem bound (p : ∀ t, tally A t % 2 = 0)
    (no : ∀ i : Fin d, ∃ v, ∀ b ∈ A, axis b i ≠ .omitOne v) :
    2*CometCore.weight A ≤ 2^d*A.length := by
  let v (i : Fin d) := Classical.choose (no i)
  have point (x : Window d) : 2*bit A x ≤ count A x := by
    have a : count A x % 2 = 0 := (totalMod A (vol x)).trans (FlareCut.evenTotal p x)
    unfold bit
    by_cases z : count A x = 0
    · have u := silent v x (fun i => Classical.choose_spec (no i)) z
      have k (t) : paint v t * tally A t % 4 = tally A t % 4 := by
        have := odd v t
        have := p t
        rw [Nat.mul_mod]
        rcases (show tally A t % 4 = 0 ∨ tally A t % 4 = 2 by omega) with h|h <;>
          rw [h] <;> omega
      rw [FlareCut.congruent x k,mass_tally] at u;omega
    omega
  have := census_mono 1 1 point
  rw [census_mul,census_count] at this
  exact this

end Ternary.LimeChecker
