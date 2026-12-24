import Ternary.HazelFees

/-! Two point occurrences and no rank one force a repeated box, including multiplicity. -/
namespace Ternary.Hazel
open Lower Chart
set_option maxHeartbeats 8400000
set_option maxRecDepth 4096

open Joint Sora Myrtle

variable {d : Nat} {L : List (Box d)} {i j k : Fin d} {v w u : Z}

theorem extract (L : List (Box d)) (h : 0 < C L 0) :
    ∃ (b : Box d) (R : List (Box d)), pairs b = 0 ∧
      ∀ f : Box d → Nat, total L f = f b + total R f := by
  unfold C at h
  induction L with
  | nil => contradiction
  | cons x L ih =>
    by_cases e : pairs x = 0
    · exact ⟨x,L,e,fun _ => total_cons ..⟩
    rw [total_cons,ite_eq_right e,Nat.zero_add] at h
    obtain ⟨b,R,hb,ht⟩ := ih h
    refine ⟨b,x::R,hb,fun f => ?_⟩
    rw [total_cons,ht,total_cons]; omega

theorem zero_axis {x : Box d} (p : pairs x = 0) (i : Fin d) : wide x i = 0 := by
  rw [← sumI_pairs] at p
  have t : wide x i ≤ sumI (wide x) := sumI_ge _ _
  exact Nat.eq_zero_of_le_zero (Nat.le_trans t (Nat.le_of_eq p))

theorem from_axes {x y : Box d} (q : ∀ i, axis x i = axis y i) : x = y := by
  induction d with
  | zero => exact Subsingleton.elim (α := Unit) x y
  | succ d ih =>
    have a : x.1 = y.1 := q 0
    have b : x.2 = y.2 := ih fun i => q i.succ
    exact Prod.ext a b

theorem twins (h : Double L) (a : C L 0 = 2) (b : C L 1 = 0) :
    ∃ (x : Box d) (R : List (Box d)), pairs x = 0 ∧ (∀ y ∈ R, 2 ≤ pairs y) ∧
      ∀ f : Box d → Nat, total L f = 2*f x + total R f := by
  obtain ⟨x,R,hx,fx⟩ := extract L (by omega)
  have c : C R 0 = 1 := by
    unfold C at a ⊢; rw [fx,hx,ite_eq_left rfl] at a; omega
  obtain ⟨y,T,hy,fy⟩ := extract R (by omega)
  have g (f) : total L f = f x + (f y + total T f) := by rw [fx,fy]
  have lo (z) (hz : z ∈ T) : 2 ≤ pairs z := by
    have p := term hz (fun r => if pairs r = 0 then 1 else 0)
    have q := term hz (fun r => if pairs r = 1 then 1 else 0)
    unfold C at a b
    rw [g,hx,hy] at a b
    simp only [ite_true] at a
    split at p <;> split at q <;> omega
  have eq : x = y := by
    apply from_axes; intro i
    have px := zero_axis hx i
    have py := zero_axis hy i
    have odd (v : Z) : (touch x i v + touch y i v) % 2 = 0 := by
      have t := (child_cost h i v).2.1
      have u : total T (fun r => if pairs r = wide r i then touch r i v else 0) = 0 := by
        apply vanish; intro r hr
        have := lo r hr; have := wide_bit r i
        rw [ite_eq_right (show pairs r ≠ wide r i by omega)]
      unfold sources at t
      rwa [g,u,hx,hy,px,py,ite_eq_left rfl,ite_eq_left rfl,Nat.add_zero] at t
    unfold touch at odd
    unfold wide at px py
    cases e : axis x i with
    | omitOne u => simp [e,isPair] at px
    | one u =>
      cases f : axis y i with
      | omitOne v => simp [f,isPair] at py
      | one v =>
        have := odd u
        simp [e,f,Side.hit] at this
        grind
  subst y
  exact ⟨x,T,hx,lo,fun f => by rw [g]; omega⟩

end Ternary.Hazel
