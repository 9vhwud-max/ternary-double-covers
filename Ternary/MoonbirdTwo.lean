import Ternary.MoonbirdBottom

/-! Exact even and odd lane identities for any fitted partial double cover. -/
namespace Ternary.Moonbird
open Lower Chart
set_option maxHeartbeats 5310000
set_option maxRecDepth 5316

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser

theorem top_bit (h : Fit e A) (p : Twice A) :
    sweep e false A high+sweep e true A high=census 1 1 (sheet A high) ∧
    2*sweep e false A high=2^d*A.length := by
  induction d with
  | zero =>
    have := high_empty_dim p
    simp only [sweep,singles,scan,census,lamp,Nat.pow_zero,Nat.one_mul,
      Bool.false_eq_true,ite_false,ite_true,Nat.zero_mul,Nat.add_zero]
    unfold sheet
    exact ⟨trivial,(Nat.two_mul _).trans this⟩
  | succ d ih =>
    cases a : e.1 with
    | some s =>
      have b := fit_const h a
      have c := const_row b p
      obtain ⟨u,v⟩ := ih (fit_row h) c
      have z (w) : high (2*total (Row A) (vol w))=0 := by
        have := CometCore.even c w
        unfold high;omega
      rw [sweep_fixed h a,sweep_fixed h a,fixed_total b high rfl z]
      rw [show (Row A).length=A.length from List.length_map _] at v
      rw [Nat.pow_succ,Nat.mul_right_comm]
      omega
    | none =>
      have l (v : Fin 3) := ih (fit_crop h v) (project_twice p v)
      have q := crop_len A
      rw [Greylag.four,pair_nil (fit_free h a),List.length_nil,Nat.add_zero] at q
      have y := congrArg (fun n => 2^d*n) q
      simp only [Nat.mul_add,←Nat.mul_assoc,←Nat.pow_succ] at y
      obtain ⟨x,t⟩ := bottom (fit_row h)
      rw [sweep_free h a,sweep_free h a,pair_count (fit_free h a),high_shift,←y]
      have := l 0;have := l 1;have := l 2
      simp only [Bool.not_true,Bool.not_false]
      omega

theorem exact_lanes (h : Fit e A) (p : Twice A) :
    2^singles e * scan e false (bit A)+2^singles e * scan e true (bit A)=
      CometCore.weight A ∧
    2*(2^singles e * scan e false (bit A))=2^d*A.length := top_bit h p

end Ternary.Moonbird
