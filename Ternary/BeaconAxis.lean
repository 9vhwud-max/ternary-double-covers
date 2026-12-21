import Ternary.AuroraSwitch

namespace Ternary.Beacon
open Active Active.Refine Active.Refine.Foot Active.Refine.Foot.Offset
  Active.Refine.Foot.Offset.Front Active.Refine.Foot.Offset.Front.Purse
open Chart Lower Corner Cascade RG SupportCode OuterPay HubBox Carrier
open Aurora AuroraPay
open scoped Classical
set_option maxHeartbeats 3000000
variable {d : Nat} {L : List (Box d)} {i j : Fin d} {x : Window d} {A : Bands d} {b : Box d}

/-- Number of pair sides on the indicated mask. -/
def widthOn (M : Band d) (b : Box d) := sumI fun j => M j * isPair (axis b j)

private theorem splitHit (x : Window d) (i : Fin d) (b : Box d) :
    2*sum3 (fun v => oddHit (put x i (some v)) b) =
      2^isPair (axis b i)*allAt i (fun y => oddHit y b) x := by
  obtain ⟨k,h⟩ := factor x b i
  simp only [allAt,sum4,sum3,oddHit,h]
  cases axis b i with
  | one j | omitOne j =>
    rcases (show j=0 ∨ j=1 ∨ j=2 by omega) with rfl|rfl|rfl <;>
      simp [isPair,overlap,Side.hit] <;> omega

/-- A block with p pair sides has 2^p completely ordinary words among
the 2^s words marking a particular occurrence. Outside weights are arbitrary. -/
theorem blockHit (s : Nat) (M : Band d) (b : Box d) (bit : ∀ i, M i ≤ 1)
    (sz : sumI M = s) (g : Window d → Nat)
    (fix : ∀ i, M i = 1 → ∀ x u, g (put x i u) = g x) :
    2^s*census 1 1 (fun x => if Aurora.hits M x = 0 then oddHit x b * g x else 0) =
      2^widthOn M b * census 1 1 (fun x => oddHit x b * g x) := by
  induction s generalizing M with
  | zero =>
    have a : M = fun _ => 0 := by
      funext j;have := sumI_ge M j;omega
    simp [a,widthOn,Aurora.hits,sumI_zero]
  | succ n ih =>
    obtain ⟨i,hi⟩ : ∃ i, M i = 1 := by
      apply Classical.byContradiction;intro no
      have a : M = fun _ => 0 := by
        funext j; have : M j ≠ 1 := fun t => no ⟨j,t⟩
        have := bit j;omega
      rw [a,sumI_zero] at sz;omega
    let R := fun j => if j=i then 0 else M j
    have ri : R i = 0 := by simp [R]
    have e (j) : M j = R j + (if j=i then 1 else 0) := by
      by_cases q : j=i <;> simp [R,q,hi]
    have w (j) : M j * isPair (axis b j) = R j * isPair (axis b j) +
        isPair (axis b i) * (if j=i then 1 else 0) := by
      by_cases q : j=i <;> simp [R,q,hi]
    have wm : widthOn M b = widthOn R b + isPair (axis b i) := by
      unfold widthOn;rw [funext w,sumI_add,sumI_mul,sumI_delta,Nat.mul_one]
    have szr : sumI R = n := by
      rw [funext e,sumI_add,sumI_delta] at sz;omega
    have rb (j) : R j ≤ 1 := by have := bit j;have := e j;omega
    have step := ih R rb szr (by
      intro j t;have := bit j;have := e j;exact fix j (by omega))
    have same (x : Window d) (v : Fin 3) : Aurora.hits M (put x i (some v)) = Aurora.hits R x := by
      rw [←silent R ri x (some v)]
      unfold Aurora.hits;apply congrArg sumI;funext j
      by_cases q : j=i
      · subst j;simp [axis_put_self]
      simp [R,q]
    let F (N : Band d) := fun x => if Aurora.hits N x = 0 then oddHit x b * g x else 0
    have pt (x : Window d) :
        2*allAt i (F M) x = 2^isPair (axis b i)*allAt i (F R) x := by
      have a := congrArg (· * g x) (splitHit x i b)
      by_cases z : Aurora.hits R x = 0
      · simp only [allAt,sum4,sum3,F,plusOne M hi x 0,same,silent R ri,fix i hi,
          z,ite_true,Nat.succ_ne_zero,ite_false,Nat.zero_add]
        simpa only [allAt,sum4,sum3,Nat.mul_assoc,Nat.add_mul] using a
      simp [allAt,sum4,sum3,F,plusOne M hi x 0,same,silent R ri,z]
    have k := congrArg (census 1 1) (funext pt)
    change census 1 1 (fun x => 2*allAt i (F M) x) =
      census 1 1 (fun x => 2^isPair (axis b i)*allAt i (F R) x) at k
    rw [census_mul,census_mul,average,average,Nat.mul_left_comm 2 4,
      Nat.mul_left_comm _ 4] at k
    have l := Nat.eq_of_mul_eq_mul_left (by decide : 0<4) k
    change 2^n*census 1 1 (F R) = _ at step
    change 2^(n+1)*census 1 1 (F M) = _
    rw [Nat.pow_succ,Nat.mul_assoc,l,Nat.mul_left_comm,step,wm,Nat.pow_add,Nat.mul_assoc,
      Nat.mul_left_comm]

end Ternary.Beacon
