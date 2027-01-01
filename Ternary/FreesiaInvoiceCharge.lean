import Ternary.FreesiaWitnessVolume

/-! Split the payment into repeats, dirt and a nearby heavy window. -/
namespace Ternary.FreesiaInvoice
open Cycle Lift
set_option maxHeartbeats 17380000
set_option maxRecDepth 17386

open Lower Chart Plover Heron Brant Cormorant Dotterel
variable {α β γ : Type} {d n m r q k : Nat}
open FreesiaPaint FreesiaRecord FreesiaRank FreesiaCube
variable {L : List (Box d)} {c : Window d} {A : List (List (Fin d))}
open FreesiaBinary
open FreesiaSame
open FreesiaChoose
open FreesiaPaid
open FreesiaWitness
theorem invoice (w : Rows 2 A) (sz : A.length=r) :
    test (Good L c A) ≤
      repeatAt A.flatten * countAt L c +
      total A.flatten (fun i => test (Tainted L A.flatten i c)) +
      sweep A.flatten (high L r) c := by
  by_cases a : Good L c A
  · rw [yes a]
    have hq : 0<2 := by decide
    by_cases nd : A.flatten.Nodup
    · by_cases clean : ∀ i ∈ A.flatten, Clean L A.flatten c i
      · obtain ⟨z,sh,hi⟩ := clean_target w nd clean a sz
        have b := resample sh (high L r)
        have hl : high L r z=1 := yes hi
        rw [hl] at b
        omega
      have ex : ∃ i ∈ A.flatten, ¬Clean L A.flatten c i := by
        apply Classical.byContradiction
        intro nh
        exact clean (fun i hi => Classical.byContradiction fun g => nh ⟨i,hi,g⟩)
      obtain ⟨i,hi,hh⟩ := ex
      obtain ⟨t,ht,hit⟩ := reaches w hq hi
      obtain ⟨x,sh,hx⟩ := (a.1 t ht).2.2
      have p : Tainted L A.flatten i c := ⟨hh,x,sh.restrict (paths_axes ht),hx i hit⟩
      have b := total_at (fun j => test (Tainted L A.flatten j c)) hi
      rw [yes p] at b
      omega
    obtain ⟨t,ht⟩ := row_alive w hq
    have h := (a.1 t ht).1
    rw [repeatAt,yes nd,Nat.one_mul]
    omega
  rw [no a]
  exact Nat.zero_le _

end Ternary.FreesiaInvoice
