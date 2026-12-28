import Ternary.GreenshankPinch

/-! A nonpoint test that bounds point multiplicities. -/
namespace Ternary.Greenshank
open Lower Chart
set_option maxHeartbeats 2590000
set_option maxRecDepth 4096

open Wall Elm CometCore Fulmar Greylag
open DawnMix
variable {d : Nat} {L M : List (Box d)} {B P : List (Box (d+1))}

/-- Even without any point tests, the surplus pays half the local multiplicity.
The empty list may be short by one. -/
theorem ledger (p : Pure L) (e : Even L) (t : Test [L] M 1) (x : Point d) :
    2^d+live L+peakAt L x ≤ L.length+M.length+1 := by
  induction d with
  | zero =>
    have k : tally L x = L.length := by
      change total L (fun _ => 1)=L.length
      rw [total_const,Nat.one_mul]
    have y := Rosefinch.at_point e x
    rw [k] at y
    unfold peakAt live
    rw [k,Nat.pow_zero]
    split <;> omega
  | succ d ih =>
    obtain ⟨i,x⟩ := x
    have sr := sound_single p e
    have step (v : Fin 3) :
        2^d+live (crop (some v) L)+peakAt (crop (some v) L) x ≤
          (crop (some v) L).length+(crop (some v) M).length+1 := by
      have r := peel_test sr t (some v)
      simp [policy] at r
      exact ih (pure_crop p _) (even_crop e _) r x
    have rest := peel_test sr t none
    simp only [policy,ite_true] at rest
    have q := price_one (sound_single (pure_crop p _) (even_crop e _)) rest (toll_small _)
    have a := step 0
    have b := step 1
    have c := step 2
    have g := live_single L
    have f := pinch e i x
    have w := four_cost L M
    by_cases o : L=[]
    · subst L
      simpa [peakAt,live,tally] using price_one sr t (by decide)
    have v : live L=1 := by simp [live,o]
    have u : live (crop none L)=0 := by simp [star_drop p,live]
    have z : peakAt (crop none L) x=0 := by simp [star_drop p,peakAt,live,tally]
    rw [Nat.pow_succ]
    simp only [Greylag.four] at g f w
    omega

end Ternary.Greenshank
