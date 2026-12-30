import Ternary.RicebirdPrice

/-! A common singleton balances arbitrary trace statistics. -/
namespace Ternary.Mannikin
open Lower Chart
set_option maxHeartbeats 5360000
set_option maxRecDepth 5366

open Rosefinch DawnMix CometCore Wall Elm Fulmar Greylag Flycatcher Goldcrest
open scoped Classical
variable {d : Nat} {e f : Sheet d} {b c : Box d} {A D M : List (Box d)}
  {B : List (Box (d+1))} {V : List (List (Box d))} {w : Window d}
open Rockthrush
open Pitohui
open Starchaser
open Moonbird
open Humminghawk
open Dawncaller
open Snowcap
open Ricebird

theorem fit_pure (h : Fit e A) (z : singles e=0) : Fit (Goldcrest.free d) A := by
  induction d with
  | zero => exact fun _ _ => trivial
  | succ d ih =>
    rw [singles] at z
    have t : singles e.2=0 := by omega
    intro b m
    have p := (h b m).1
    have k : b.2 ∈ Row A := List.mem_map.mpr ⟨b,m,rfl⟩
    refine ⟨?_,ih (fit_row h) t _ k⟩
    change isPair b.1=1
    cases q : e.1 with
    | none => simpa [q] using p
    | some s =>
      have a : b.1=s := by simpa [q] using p
      cases s <;> simp [q,zed,t,a,isPair] at z ⊢

theorem vanish_single {a : Fin 3} (h : Single B a) (g : Nat → Nat) (z : g 0=0) :
    scan (Goldcrest.free (d+1)) false (sheet B g)=
    scan (Goldcrest.free (d+1)) true (sheet B g) := by
  rw [scan_split,scan_split,Goldcrest.free]
  rcases show a=0 ∨ a=1 ∨ a=2 by omega with rfl|rfl|rfl <;>
    simp [port,sheet,single_sum h,overlap,Side.hit,z,scan_zero,Nat.add_comm]

theorem vanish (h : Fit e A) (p : 0<singles e) (g : Nat → Nat) (z : g 0=0) :
    scan (Goldcrest.free d) false (sheet A g)=scan (Goldcrest.free d) true (sheet A g) := by
  induction d generalizing g with
  | zero => contradiction
  | succ d ih =>
    have a : DoubleSide A ∧ 0<singles e.2 ∨ ∃ v, Single A v := by
      rw [singles] at p
      cases q : e.1 with
      | none => exact .inl ⟨fit_free h q,by simpa [q] using p⟩
      | some s =>
        cases s with
        | one v => exact .inr ⟨v,fit_const h q⟩
        | omitOne v =>
          refine .inl ⟨?_,by simpa [q,zed] using p⟩
          intro b m;rw [fit_const h q b m];rfl
    rcases a with ⟨u,k⟩|⟨v,j⟩
    · have x := ih (fit_row h) k (shift g) (by simpa [shift] using z)
      have l (v) := ih (fit_crop h v) k g z
      rw [scan_split,scan_split,Goldcrest.free]
      simp only [port,Nat.one_mul,Bool.not_true,Bool.not_false,sheet,double_sum u,letter_sum]
      unfold sheet shift at x
      have i := l 0;have j := l 1;have y := l 2
      unfold sheet at i j y
      rw [x,i,j,y]
    exact vanish_single j g z

end Ternary.Mannikin
