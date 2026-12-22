import Ternary.LimeHueConflict

namespace Ternary.LimeHue
open Lower Chart DawnMix CometCore CometInd HaloAxis KiteFace SupportCode
open Active Active.Refine Active.Refine.Foot.Offset.Carrier
open scoped Classical
set_option maxHeartbeats 2300000
variable {d : Nat} {A M : List (Box (d+1))}

private theorem select (A : List (Box (d+1))) (i : Fin (d+1)) {j v : Fin 3} (u : v≠j) :
    ∃ R : List (Box d), ∀ f,
      total (restrictList A i v) f = total (hue A i j) (fun b => f (shrink b i)) + total R f := by
  induction A with
  | nil => exact ⟨[],fun _ => by simp [hue,restrictList]⟩
  | cons b A ih =>
    obtain ⟨R,w⟩ := ih
    by_cases p : axis b i=.omitOne j
    · refine ⟨R,fun f => ?_⟩
      specialize w f
      simp [hue,restrict_total,p,Side.hit,u] at w ⊢;omega
    by_cases q : (axis b i).hit v = 1
    · refine ⟨shrink b i :: R,fun f => ?_⟩
      specialize w f
      simp [hue,restrict_total,p,q] at w ⊢;omega
    have t : (axis b i).hit v = 0 := by
      cases e : axis b i <;> rw [e] at q <;> simp only [Side.hit] at * <;> split <;> grind
    refine ⟨R,fun f => ?_⟩
    specialize w f
    simp [hue,restrict_total,p,t] at w ⊢;omega

private theorem improved (L : List (Box d)) {a b : Box d} {R : List (Box d)}
    (e : ∀ f, total L f = total (a::b::R) f) (h : Twice L)
    (u : ∀ x, oddHit x a + oddHit x b ≤ 1) :
    6*CometCore.weight L + 4*2^d ≤ 2^d*(L.length*(L.length+1)) := by
  have n := e (fun _ => 1)
  rw [total_const,total_const,Nat.one_mul,Nat.one_mul] at n
  have t : Twice (a::b::R) := by
    intro y
    have p : tally L y = tally (a::b::R) y := e (fun b => hit b y)
    rw [←p];exact h y
  have q : CometCore.weight L = CometCore.weight (a::b::R) := by
    unfold CometCore.weight
    apply congrArg (census 1 1);funext x
    rw [bit,bit,e]
  have := CometCore.density t
  have := Nat.mul_le_mul_left (2^d) (twoMiss R t u)
  rw [q,n]
  grind

theorem save (lo : KiteCore.Local A M) (h : Mixed A M) (bad : A.length + M.length < 2^(d+1))
    (i : Fin (d+1)) (all : ∀ b ∈ A, ∃ v, axis b i = .omitOne v) {v j : Fin 3}
    (u : v≠j) (small : (hue A i j).length=2) :
    6*CometCore.weight (restrictList A i v) + 4*2^d ≤
      2^d*((restrictList A i v).length*((restrictList A i v).length+1)) := by
  have p := (KiteFace.width lo h bad i all j).2 small
  obtain ⟨R,w⟩ := select A i u
  generalize hue A i j = H at small p w
  cases H with
  | nil => simp at small
  | cons a H =>
    cases H with
    | nil => simp at small
    | cons b H =>
      have e : H=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small;omega)
      subst H
      apply improved _ (a:=shrink a i) (b:=shrink b i) (R:=R) _ (EmberLift.twice (sliceMixed h i v))
      · intro x;specialize p x;simp [K,traceAt] at p;exact p
      intro f;specialize w f;simp only [total_cons,total_nil] at *;omega

end Ternary.LimeHue
