import Ternary.JasmineGlobalFrequency

/-! An exponential exceptional set for bounded multiplicities. -/
namespace Ternary.JasmineGlobal
open Cycle Lift
set_option maxHeartbeats 19280000
set_option maxRecDepth 19286

variable {q n j c r D : Nat}
open JasmineRounding
open JasmineMargin JasmineJoint
open Lower Chart FuchsiaSpread
variable {A : List (Box n)} {x : Window n}
open JasmineTransfer JasmineDense JasmineExponent
open GentianVolume (volume)
variable {b i : Nat}
theorem capped (A : List (Box n)) (w : 2≤q)
    (h : (12*q)^2*width q i≤n)
    (e : ∀ x, GentianSelect.number A x≤(2^i)^q+1) :
    2^i*volume (fun x => ¬Close q A x)≤A.length*2^n := by
  have p : 0<width q i := by unfold width; omega
  obtain ⟨r,c,a,t,u,d,f⟩ := choose p w h
  apply Nat.le_trans _ (JasmineDensity.light A a (Nat.le_refl _) t u f w rfl e)
  apply Nat.mul_le_mul_left
  apply GentianCouple.monotone
  exact fun _ y z => y (translate (by omega) d z)

end Ternary.JasmineGlobal
