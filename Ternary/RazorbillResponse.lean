import Ternary.RazorbillUniqueness

/-! Both directions of the finite response test, without linear algebra imports. -/
namespace Ternary.Razorbill
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open scoped Classical
open Peafowl
variable {α β : Type} {d n r s : Nat}

def response (D : Base α) (T : α → α → Bool) (J z : Mask α) : Mask α :=
  fun i => if J i then Bool.xor (flow D T z i) (z i && !flow D T J i) else z i

variable (D : Base α) (T : α → α → Bool)

theorem response_step (J x y : Mask α) :
    response D T J (plusMask x y) = plusMask (response D T J x) (response D T J y) := by
  funext i
  simp only [response,flow_plus,plusMask]
  cases J i
  · rfl
  have u (a b c d t : Bool) :
      Bool.xor (Bool.xor a b) (Bool.xor c d && !t) =
        Bool.xor (Bool.xor a (c && !t)) (Bool.xor b (d && !t)) := by
    revert a b c d t; decide
  exact u _ _ _ _ _

theorem response_zero (J z : Mask α) :
    response D T J z = empty α ↔ accept D T J z = true := by
  have same (a b : Bool) : Bool.xor a b = false ↔ a = b := by revert a b; decide
  rw [accept_iff]
  constructor
  · intro e
    constructor
    · intro i hi
      have k := congrFun e i
      cases p : J i
      · simp [response,empty,hi,p] at k
      · rfl
    · intro i hi
      have k := congrFun e i
      exact (same _ _).mp (by simpa [response,hi,empty] using k)
  · rintro ⟨f,g⟩
    funext i
    cases p : J i
    · have v : z i = false := by
        cases k : z i
        · rfl
        · exact False.elim (by rw [f i k] at p; contradiction)
      simp [response,p,v,empty]
    · simp [response,p,g i p,empty]

theorem response_inj {J : Mask α} (h : keep D T J = true) (x y : Mask α)
    (q : response D T J x = response D T J y) : x = y := by
  have g := (keep_iff D T J).mp h (plusMask x y) ((response_zero _ _ _ _).mp (by
    rw [response_step,q]
    funext i; simp [plusMask,empty]))
  have k := congrArg (plusMask x) g
  rw [plus_twice,plus_right] at k
  exact k.symm

theorem response_onto {J : Mask α} (h : keep D T J = true) (y : Mask α) :
    ∃ x, response D T J x = y := by
  let A := D.bits.map (response D T J)
  by_cases m : y ∈ A
  · obtain ⟨x,_,k⟩ := List.mem_map.mp m
    exact ⟨x,k⟩
  have nd : (y :: A).Nodup := List.nodup_cons.mpr ⟨m,
    distinct_map D.simple (fun x _ z _ => response_inj D T h x z)⟩
  have le := nd.length_le_of_subset (l₂ := D.bits) (fun _ _ => D.complete _)
  simp [A] at le
  omega

theorem response_sub {J x : Mask α} (g : sub (response D T J x) J) : sub x J := by
  intro i h
  cases v : J i
  · have u := g i (by simp [response,v,h])
    rw [v] at u; contradiction
  · rfl

end Ternary.Razorbill
