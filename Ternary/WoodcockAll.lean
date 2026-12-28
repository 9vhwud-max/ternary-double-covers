import Ternary.WoodcockPay

/-! Sharp prices for partial doubles with arbitrary sides through thirteen. -/
namespace Ternary.Woodcock
open Lower Chart
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

open Rosefinch DawnMix CometCore HaloAxis HaloLiftAxis KiteFace KiteCore
open scoped Classical
variable {d : Nat} {A M : List (Box d)} {L U : List (Box (d+1))}
  {i : Fin (d+1)} {j k : Fin d}


theorem no_singles (q : ∀ i, total L (HaloAxis.flag i)=0) :
    Elm.Pure L := by
  have ap {n : Nat} (b : Box n) (u : ∀ i, ∃ v, axis b i=.omitOne v) : Wall.AllPair b := by
    induction n with
    | zero => trivial
    | succ m ih =>
      obtain ⟨v,g⟩ := u 0
      change b.1=.omitOne v at g
      obtain ⟨s,r⟩ := b
      change s=.omitOne v at g
      subst s
      exact ih r (fun i => u i.succ)
  exact fun b m => ap b (fun i => Mint.pairs (q i) b m)

theorem old_sizes (p : Twice A) (s : A.length≤12) (ne : A.length≠8) :
    16*CometCore.weight A≤2^d*peak A.length := by
  have q : Shearwater.rate A.length≤peak A.length :=
    (by decide +kernel : ∀ n : Fin 13, n.val≠8 → Shearwater.rate n.val≤peak n.val)
      ⟨A.length,by omega⟩ ne
  exact Nat.le_trans (Shearwater.layer (Shearwater.twelve d) p s) (Nat.mul_le_mul_left _ q)

theorem all_prices (d) : Priced d := by
  induction d with
  | zero =>
    intro A p _
    have u := p ()
    change total A (fun _ => 1)=0 ∨ total A (fun _ => 1)=2 at u
    rw [total_const,Nat.one_mul] at u
    exact old_sizes p (by omega) (by omega)
  | succ d ih =>
    intro L p s
    by_cases a : L.length≠8 ∧ L.length≤12
    · exact old_sizes p a.2 a.1
    by_cases f : ∀ i, total L (HaloAxis.flag i)=0
    · exact pure_price p (no_singles f) s
    obtain ⟨i,x⟩ : ∃ i, total L (HaloAxis.flag i)≠0 :=
      Classical.byContradiction (fun no => f (fun i => Classical.byContradiction (fun z => no ⟨i,z⟩)))
    by_cases l : total L (HaloAxis.flag i)=L.length
    · exact all_single ih p s i l
    rcases show L.length=8 ∨ L.length=13 by omega with e|e
    · have w : ¬∃ v, ∀ b∈L, axis b i=.one v := by
        rintro ⟨v,m⟩
        apply l
        rw [←Nat.one_mul L.length,←total_const]
        unfold total
        apply congrArg List.sum
        exact List.map_congr_left fun b z => by
          simp only [flag,m b z,show size (.one v)=1 from (by decide : ∀ v, size (.one v)=1) v]
      have u := small_column (Shearwater.partial_even p) (by omega) i x w
      have t := NovaCover.dominates L
      rw [e,show lowerPeak 8=114 by decide,Nat.mul_comm _ 114] at u
      rw [e,show peak 8=120 by decide,Nat.mul_comm _ 120]
      omega
    by_cases y : 2^(d+1)*L.length≤CometCore.weight L
    · exact mixed_thirteen ih (minimal p s y) e i x l
    rw [e,Nat.mul_comm] at y
    rw [e,show peak 13=212 by decide,Nat.mul_comm (2^(d+1))]
    omega

end Ternary.Woodcock
